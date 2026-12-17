/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

/*
 * dump_strings: the stable names Redex computes for a build's input dexes.
 *
 *   dump_strings [--proguard-map=<map>] [-j <jars>]... [-p <pg config>]...
 *                [--config=<redex config>] [--render=<records>]
 *                [--resolve=<rows> [--exact]] <out.tsv> <input.dex>...
 *
 * To reproduce a build's names, supply the same input dexes, library jars,
 * ProGuard configurations and Redex configuration. `--config` corresponds to
 * `redex-all -c`; `--proguard-map` overrides the map named there. Decodes the
 * input dexes to linear IR, then renders and names only classes whose
 * deobfuscated names carry a compiler ordinal, and writes one line per such
 * class, sorted by class:
 *
 *   <class>\t<stable name descriptor>\t<code units>\t<items>
 *
 * `<class>` is the deobfuscated descriptor, written without transcoding:
 * dex-origin names keep their modified UTF-8 bytes, and names supplied by a
 * ProGuard map keep the map's bytes. The key file written by
 * `emit_stable_class_keys` uses standard UTF-8. If the map gives two classes
 * with a compiler ordinal one name, both get a line with that name, ordered by
 * their input-dex names; the table does not say which is which. `<code units>`
 * estimates the size of the class's methods in 16-bit units
 * (`IRCode::estimate_code_units`), not their encoded size in the input;
 * `<items>` counts the sketch's inputs. The resolver's sketch margin depends on
 * it, so a reference resolver needs it to match Redex.
 *
 * Each output is written to `<output>.tmp.<pid>`, which the run creates.
 * Every temporary file is closed before any output is replaced, so a run that
 * fails before that leaves the outputs as they were. The renames are
 * separate and run in order (`<out.tsv>`, `<records>`, `<rows>.resolved`): if
 * one fails, the outputs before it have already been replaced. A failed run
 * removes its temporary files; a killed run can leave one behind. An output
 * that is a dex, an existing non-regular file, or any input (dexes, map,
 * configurations, the files they `-include`, jars) is refused, as are two
 * outputs that are one file.
 *
 * With `--render`, it also writes each such class's rendering and the inputs
 * of its name for `check_derivation.py`. Each field is a line
 * `<field> <byte length>`, then exactly that many bytes, then a newline; a
 * `class` field starts each record.
 *
 * Pass one list in `<rows>`, one descriptor per nonempty line (LF or CRLF).
 * `--resolve` matches it against the build represented by `<out.tsv>`. Add
 * `--exact` to disable fallback matches. It writes `<rows>.resolved`: a line
 * `mode\t<all_steps or exact_only>`, then one line
 * `<row>\t<match>\t<class>,...` per distinct row, sorted by row. A class is
 * `<line>:<name>`, its 1-based line in `<out.tsv>`, so classes that share a
 * name stay distinct. `compare_resolvers.py` checks it against `resolve_ref.py`
 * in the mode it records.
 */

#include <algorithm>
#include <array>
#include <cerrno>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include <json/value.h>

#include "DexClass.h"
#include "DexLoader.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "DexVersion.h"
#include "DuplicateClasses.h"
#include "GlobalConfig.h"
#include "IRCode.h"
#include "JsonWrapper.h"
#include "LibraryJars.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardParser.h"
#include "RedexContext.h"
#include "StableClassKey.h"
#include "ToolsCommon.h"

namespace {

// Whether `path` is an existing dex, even one whose name does not end in
// `.dex`, so that `run` can refuse it as an output: true for a regular file
// that starts with DEX's magic; nullopt for a regular file that cannot be read,
// which may be a dex. Other files are not read: probing a pipe such as
// `/dev/stdout` could block on this process's own output.
std::optional<bool> is_existing_dex(const std::string& path) {
  std::error_code ec;
  if (!std::filesystem::is_regular_file(path, ec)) {
    return false;
  }
  std::ifstream in(path, std::ios::binary);
  char magic[4] = {};
  in.read(magic, sizeof(magic));
  if (!in.is_open() || in.bad()) {
    return std::nullopt;
  }
  return in.gcount() == sizeof(magic) && std::string_view(magic, 4) == "dex\n";
}

// Resolves `path` through its symbolic links, even when the last link points to
// a file that does not exist yet, and normalizes it.
std::filesystem::path file_of(const std::string& path, std::error_code& ec) {
  namespace fs = std::filesystem;
  fs::path file = fs::absolute(path, ec);
  // A bound on the chain, as the kernel's 40 for path resolution. A file
  // that does not exist yet ends the chain: it is what the path names.
  for (int links = 0; links < 40 && !ec; ++links) {
    std::error_code missing;
    if (!fs::is_symlink(fs::symlink_status(file, missing))) {
      break;
    }
    auto target = fs::read_symlink(file, ec);
    if (!ec) {
      file = target.is_absolute() ? target : file.parent_path() / target;
    }
  }
  if (ec) {
    return {};
  }
  return fs::weakly_canonical(file, ec);
}

// Return true if the two paths can be identified as the same file. Failure to
// resolve a path does not establish a match.
bool same_file(const std::string& a, const std::string& b) {
  namespace fs = std::filesystem;
  std::error_code ec;
  if (fs::exists(a, ec) && fs::exists(b, ec)) {
    // Hard links too.
    return fs::equivalent(a, b, ec);
  }
  std::error_code ea;
  std::error_code eb;
  auto fa = file_of(a, ea);
  auto fb = file_of(b, eb);
  if (ea || eb || fa.filename() != fb.filename()) {
    return false;
  }
  // A file not created yet: the same name in one directory, however the
  // directory is reached (a bind mount, a link to it).
  if (fs::exists(fa.parent_path(), ec) && fs::exists(fb.parent_path(), ec)) {
    return fs::equivalent(fa.parent_path(), fb.parent_path(), ec);
  }
  return fa == fb;
}

void field(std::ostream& out, std::string_view name, std::string_view bytes) {
  out << name << ' ' << bytes.size() << '\n';
  out.write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
  out << '\n';
}

// A stream buffer that writes to the file descriptor it owns, so that a
// stream writes the very file an exclusive `open` created.
class FdBuf : public std::streambuf {
 public:
  explicit FdBuf(int fd) : m_fd(fd) {
    setp(m_buf.data(), m_buf.data() + m_buf.size());
  }
  ~FdBuf() override { close(); }
  FdBuf(const FdBuf&) = delete;
  FdBuf& operator=(const FdBuf&) = delete;

  // Writes what is buffered and closes the descriptor. Returns true only if
  // every byte was written and the close succeeded.
  bool close() {
    if (m_fd >= 0) {
      write_buffer();
      m_ok = ::close(m_fd) == 0 && m_ok;
      m_fd = -1;
    }
    return m_ok;
  }

 protected:
  int_type overflow(int_type c) override {
    if (!write_buffer()) {
      return traits_type::eof();
    }
    if (!traits_type::eq_int_type(c, traits_type::eof())) {
      *pptr() = traits_type::to_char_type(c);
      pbump(1);
    }
    return traits_type::not_eof(c);
  }

  int sync() override { return write_buffer() ? 0 : -1; }

 private:
  bool write_buffer() {
    for (const char* p = pbase(); m_ok && p < pptr();) {
      auto n = ::write(m_fd, p, static_cast<size_t>(pptr() - p));
      if (n < 0 && errno == EINTR) {
        continue;
      }
      if (n <= 0) {
        m_ok = false;
        break;
      }
      p += n;
    }
    setp(m_buf.data(), m_buf.data() + m_buf.size());
    return m_ok;
  }

  int m_fd;
  std::array<char, 1 << 16> m_buf{};
  bool m_ok{true};
};

// One output, written first to a temporary file beside `path`. This run
// creates the temporary file, which must not exist yet. Once `close` has
// succeeded for every output, `move_into_place` renames it to `path`. A
// `Staged` destroyed before `move_into_place` succeeds removes the temporary
// file, provided it created that file.
struct Staged {
  explicit Staged(std::string path)
      : path(std::move(path)), temp(temp_of(this->path)) {}
  ~Staged() {
    if (created && !moved) {
      buf->close();
      std::error_code ec;
      std::filesystem::remove(temp, ec);
    }
  }
  Staged(const Staged&) = delete;
  Staged& operator=(const Staged&) = delete;

  static std::string temp_of(const std::string& path) {
    return path + ".tmp." + std::to_string(::getpid());
  }

  // Creates the temporary file, and fails when it exists already; `out`
  // then writes it through the descriptor that created it, bytes as given
  // (lines end in `\n` alone, as readers split them).
  bool open() {
    int fd =
        ::open(temp.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0666);
    if (fd < 0) {
      return false;
    }
    created = true;
    buf = std::make_unique<FdBuf>(fd);
    out.rdbuf(buf.get());
    return true;
  }

  // Returns true only if no write failed, including the final flush, and the
  // descriptor closed.
  bool close() {
    out.flush();
    return !out.fail() && buf->close();
  }

  bool move_into_place() {
    std::error_code ec;
    std::filesystem::rename(temp, path, ec);
    moved = !ec;
    return moved;
  }

  std::string path;
  std::string temp;
  std::unique_ptr<FdBuf> buf;
  std::ostream out{nullptr};
  bool created{false};
  bool moved{false};
};

// The spelling of a match in `<rows>.resolved`, as `resolve_ref.py` names it.
std::string_view match_name(stable_class_key::Match match) {
  using stable_class_key::Match;
  switch (match) {
  case Match::EXACT:
    return "exact";
  case Match::SITE:
    return "site";
  case Match::SKETCH:
    return "sketch";
  case Match::OUTER:
    return "outer";
  case Match::DUPLICATE:
    return "dup";
  case Match::AMBIGUOUS:
    return "ambiguous";
  case Match::UNMATCHED:
    return "unmatched";
  }
  not_reached();
}

constexpr std::string_view USAGE =
    "usage: dump_strings [--proguard-map=<map>] [-j <jars>]... "
    "[-p <pg config>]... [--config=<redex config>] [--render=<records>] "
    "[--resolve=<rows> [--exact]] <out.tsv> <input.dex>...\n";
constexpr std::string_view PROGUARD_MAP = "--proguard-map=";
constexpr std::string_view JARPATH = "--jarpath=";
constexpr std::string_view PROGUARD_CONFIG = "--proguard-config=";
constexpr std::string_view CONFIG = "--config=";
constexpr std::string_view RENDER = "--render=";
constexpr std::string_view RESOLVE = "--resolve=";
constexpr std::string_view EXACT = "--exact";

int run(int argc, char** argv) {
  std::optional<std::string> map_path;
  std::optional<std::string> config_path;
  std::vector<std::string> jar_paths;
  std::vector<std::string> pg_config_paths;
  std::optional<std::string> render_path;
  std::optional<std::string> resolve_path;
  bool exact_only = false;
  std::vector<std::string> args;
  for (int i = 1; i < argc; ++i) {
    std::string arg = argv[i];
    // `-j <jars>` and `-p <config>`, as redex-all takes them.
    if ((arg == "-j" || arg == "-p") && i + 1 == argc) {
      std::cerr << "dump_strings: " << arg << " requires a value\n" << USAGE;
      return 2;
    }
    if (arg == "-j") {
      jar_paths.emplace_back(argv[++i]);
    } else if (arg == "-p") {
      pg_config_paths.emplace_back(argv[++i]);
    } else if (arg.starts_with(JARPATH)) {
      jar_paths.push_back(arg.substr(JARPATH.size()));
    } else if (arg.starts_with(PROGUARD_CONFIG)) {
      pg_config_paths.push_back(arg.substr(PROGUARD_CONFIG.size()));
    } else if (arg.starts_with(CONFIG) && config_path) {
      std::cerr << "dump_strings: --config given twice\n" << USAGE;
      return 2;
    } else if (arg.starts_with(CONFIG)) {
      config_path = arg.substr(CONFIG.size());
    } else if (arg == EXACT) {
      exact_only = true;
    } else if (arg.starts_with(RESOLVE) && resolve_path) {
      std::cerr << "dump_strings: --resolve given twice\n" << USAGE;
      return 2;
    } else if (arg.starts_with(RESOLVE)) {
      if (arg.size() == RESOLVE.size()) {
        std::cerr << "dump_strings: --resolve requires a path\n" << USAGE;
        return 2;
      }
      resolve_path = arg.substr(RESOLVE.size());
    } else if (arg.starts_with(PROGUARD_MAP) && map_path) {
      std::cerr << "dump_strings: --proguard-map given twice\n" << USAGE;
      return 2;
    } else if (arg.starts_with(PROGUARD_MAP)) {
      if (arg.size() == PROGUARD_MAP.size()) {
        std::cerr << "dump_strings: --proguard-map requires a path\n" << USAGE;
        return 2;
      }
      map_path = arg.substr(PROGUARD_MAP.size());
    } else if (arg.starts_with(RENDER) && render_path) {
      std::cerr << "dump_strings: --render given twice\n" << USAGE;
      return 2;
    } else if (arg.starts_with(RENDER)) {
      if (arg.size() == RENDER.size()) {
        std::cerr << "dump_strings: --render requires a path\n" << USAGE;
        return 2;
      }
      render_path = arg.substr(RENDER.size());
    } else if (arg.starts_with("-")) {
      std::cerr << "dump_strings: unknown option " << arg << "\n" << USAGE;
      return 2;
    } else {
      args.push_back(arg);
    }
  }
  if (args.size() < 2) {
    std::cerr << USAGE;
    return 2;
  }
  if (exact_only && !resolve_path) {
    std::cerr << "dump_strings: --exact requires --resolve\n" << USAGE;
    return 2;
  }
  auto mode = exact_only ? stable_class_key::ResolveMode::EXACT_ONLY
                         : stable_class_key::ResolveMode::ALL_STEPS;
  Json::Value config(Json::objectValue);
  if (config_path) {
    if (!std::ifstream(*config_path)) {
      std::cerr << "dump_strings: cannot read " << *config_path << "\n";
      return 1;
    }
    try {
      config = redex::parse_config(*config_path);
    } catch (const std::exception& e) {
      std::cerr << "dump_strings: cannot read " << *config_path << ": "
                << e.what() << "\n";
      return 1;
    }
    if (!config.isObject()) {
      std::cerr << "dump_strings: " << *config_path
                << " is no Redex configuration\n";
      return 1;
    }
  }
  if (!map_path && config.isMember("proguard_map") &&
      !config["proguard_map"].asString().empty()) {
    map_path = config["proguard_map"].asString();
  }
  // As redex-all reads them: the configuration's `proguard` section may fix
  // the base directory, then each ProGuard configuration in order.
  keep_rules::ProguardConfiguration pg_config;
  if (config.isMember("proguard")) {
    ProguardConfig pg_conf{};
    pg_conf.parse_config(JsonWrapper(config.get("proguard", Json::Value())));
    if (!pg_conf.frozen_basedirectory.empty()) {
      pg_config.basedirectory = pg_conf.frozen_basedirectory;
      pg_config.frozen_basedirectory = true;
    }
  }
  for (const auto& path : pg_config_paths) {
    if (!std::ifstream(path)) {
      std::cerr << "dump_strings: cannot read " << path << "\n";
      return 1;
    }
    keep_rules::proguard_parser::parse_file(path, &pg_config);
  }
  auto jars = library_jars::collect(pg_config.libraryjars, jar_paths);
  // No output may be a dex or an input, and no two outputs may be one file:
  // otherwise the run would overwrite what it reads or writes, as when the
  // tsv argument is forgotten and a dex takes its place.
  std::vector<std::string> outputs{args[0]};
  if (render_path) {
    outputs.push_back(*render_path);
  }
  std::vector<std::string> inputs(args.begin() + 1, args.end());
  if (map_path) {
    inputs.push_back(*map_path);
  }
  if (config_path) {
    inputs.push_back(*config_path);
  }
  inputs.insert(inputs.end(), pg_config_paths.begin(), pg_config_paths.end());
  inputs.insert(inputs.end(), jars.begin(), jars.end());
  // The files the ProGuard configurations `-include`.
  inputs.insert(inputs.end(), pg_config.already_included.begin(),
                pg_config.already_included.end());
  if (resolve_path) {
    outputs.push_back(*resolve_path + ".resolved");
    inputs.push_back(*resolve_path);
  }
  bool clash = false;
  for (size_t i = 0; i < outputs.size(); ++i) {
    // Refuse a dex by spelling, by resolved path or by contents, including an
    // unreadable file that may be a dex.
    std::error_code ec;
    // An existing output must be a regular file: renaming over a directory
    // fails at the end, and over a pipe would bypass its reader.
    clash = clash ||
            (std::filesystem::exists(outputs[i], ec) &&
             !std::filesystem::is_regular_file(outputs[i], ec)) ||
            outputs[i].ends_with(".dex") ||
            file_of(outputs[i], ec).extension() == ".dex" ||
            is_existing_dex(outputs[i]).value_or(true);
    for (size_t j = i + 1; j < outputs.size(); ++j) {
      clash = clash || same_file(outputs[i], outputs[j]);
    }
    for (const auto& in : inputs) {
      clash = clash || same_file(outputs[i], in);
    }
  }
  if (clash) {
    std::cerr << "dump_strings: an output is a dex, a file it cannot read, "
                 "an input or the other output\n"
              << USAGE;
    return 2;
  }
  ProguardMap map;
  if (map_path) {
    if (!std::ifstream(*map_path)) {
      std::cerr << "dump_strings: cannot read " << *map_path << "\n";
      return 1;
    }
    map = ProguardMap(*map_path,
                      config.get("use_new_rename_map", false).asBool());
  }
  // Finish writing and closing both temporary files before replacing either
  // destination. The two renames are separate; the table is replaced first.
  Staged tsv(args[0]);
  if (!tsv.open()) {
    std::cerr << "dump_strings: cannot write " << args[0] << "\n";
    return 1;
  }
  std::vector<std::string> rows;
  if (resolve_path) {
    std::ifstream in(*resolve_path, std::ios::binary);
    if (!in) {
      std::cerr << "dump_strings: cannot read " << *resolve_path << "\n";
      return 1;
    }
    for (std::string line; std::getline(in, line);) {
      if (line.ends_with('\r')) {
        line.pop_back();
      }
      if (!line.empty()) {
        rows.push_back(line);
      }
    }
    // A read error also ends the loop. A partial list can lack a rival row and
    // change a match, so fail instead.
    if (in.bad()) {
      std::cerr << "dump_strings: cannot read " << *resolve_path << "\n";
      return 1;
    }
  }
  // On a case-insensitive file system, two output names can be one file, and so
  // can their temporary files. Compare each output's temporary file with those
  // staged before it, without touching the outputs.
  std::vector<const Staged*> staged{&tsv};
  auto aliases = [&staged](const std::string& path) {
    auto temp = Staged::temp_of(path);
    return std::any_of(staged.begin(), staged.end(), [&](const Staged* s) {
      std::error_code ec;
      return std::filesystem::equivalent(s->temp, temp, ec);
    });
  };
  std::optional<Staged> resolved;
  if (resolve_path) {
    if (aliases(*resolve_path + ".resolved")) {
      std::cerr << "dump_strings: two outputs are one file\n" << USAGE;
      return 2;
    }
    resolved.emplace(*resolve_path + ".resolved");
    if (!resolved->open()) {
      std::cerr << "dump_strings: cannot write " << *resolve_path
                << ".resolved\n";
      return 1;
    }
    staged.push_back(&*resolved);
  }
  std::optional<Staged> records;
  if (render_path) {
    if (aliases(*render_path)) {
      std::cerr << "dump_strings: two outputs are one file\n" << USAGE;
      return 2;
    }
    records.emplace(*render_path);
    if (!records->open()) {
      std::cerr << "dump_strings: cannot write " << *render_path << "\n";
      return 1;
    }
  }
  dup_classes::read_dup_class_allowlist(JsonWrapper(config));
  DexStoresVector stores;
  stores.emplace_back("classes");
  for (size_t i = 1; i < args.size(); ++i) {
    const auto* location = DexLocation::make_location("dex", args[i]);
    auto classes = load_classes_from_dex(
        location, /* stats */ nullptr, /* input_dex_version */ nullptr,
        /* balloon */ true, /* throw_on_balloon_error */ true,
        // Accept dex files up to version 039: the renderer handles every
        // reference they can hold.
        dex_version::kConstMethodHandles);
    stores[0].add_classes(std::move(classes));
  }
  Scope external_classes;
  try {
    library_jars::load(jars, config, &external_classes);
  } catch (const std::exception& e) {
    std::cerr << "dump_strings: a library jar could not be loaded: " << e.what()
              << "\n";
    return 1;
  }
  apply_deobfuscated_names(stores[0].get_dexen(), map);
  auto scope = build_class_scope(stores);
  // Sort by the class column; break ties between equal deobfuscated names by
  // input-dex name.
  std::sort(scope.begin(), scope.end(),
            [](const DexClass* a, const DexClass* b) {
              auto na = a->get_deobfuscated_name().str();
              auto nb = b->get_deobfuscated_name().str();
              return na != nb ? na < nb : compare_dexclasses(a, b);
            });

  // What `<out.tsv>` holds, for `--resolve`: names, sketch items and lines.
  UnorderedMap<const DexClass*, stable_class_key::StableName> names;
  UnorderedMap<const DexClass*, uint32_t> sketch_items;
  UnorderedMap<const DexClass*, size_t> line_of;
  stable_class_key::Renderer renderer(scope);
  for (const auto* cls : scope) {
    auto prefix = stable_class_key::class_prefix(cls);
    if (!prefix) {
      continue;
    }
    auto rendering = renderer.render(cls);
    auto name = stable_class_key::derive(*prefix, rendering);
    size_t code_units = 0;
    for (const auto* m : cls->get_all_methods()) {
      if (const auto* code = m->get_code()) {
        code_units += code->estimate_code_units();
      }
    }
    auto cls_name = cls->get_deobfuscated_name().str();
    tsv.out << cls_name << '\t' << name.descriptor() << '\t' << code_units
            << '\t' << rendering.sketch_tokens.size() << '\n';
    if (resolve_path) {
      names.emplace(cls, name);
      sketch_items.emplace(cls, rendering.sketch_tokens.size());
      line_of.emplace(cls, line_of.size() + 1);
    }
    if (!records) {
      continue;
    }
    auto& out = records->out;
    field(out, "class", cls_name);
    field(out, "prefix", *prefix);
    field(out, "token", name.str());
    field(out, "text", rendering.text);
    field(out, "origin_offset", std::to_string(rendering.origin_offset));
    field(out, "enclosing_name", rendering.enclosing_name);
    field(out, "access", std::to_string(rendering.access));
    field(out, "super", rendering.super_name);
    field(out, "interfaces", std::to_string(rendering.interface_names.size()));
    for (const auto& i : rendering.interface_names) {
      field(out, "interface", i);
    }
    field(out, "has_inner_class", rendering.has_inner_class ? "1" : "0");
    field(out, "anonymous", rendering.inner_class_is_anonymous ? "1" : "0");
    field(out, "tokens", std::to_string(rendering.sketch_tokens.size()));
    for (const auto& t : rendering.sketch_tokens) {
      field(out, "t", t);
    }
  }
  if (resolved) {
    stable_class_key::Index index(names, sketch_items);
    auto& out = resolved->out;
    out << "mode\t" << (exact_only ? "exact_only" : "all_steps") << '\n';
    for (const auto& [row, res] :
         stable_class_key::resolve(rows, index, mode)) {
      out << row << '\t' << match_name(res.match) << '\t';
      for (size_t i = 0; i < res.classes.size(); ++i) {
        out << (i > 0 ? "," : "") << line_of.at(res.classes[i]) << ':'
            << res.classes[i]->get_deobfuscated_name().str();
      }
      out << '\n';
    }
  }
  // Every output flushed before any replaces its destination.
  if (!tsv.close() || (records && !records->close()) ||
      (resolved && !resolved->close()) || !tsv.move_into_place() ||
      (records && !records->move_into_place()) ||
      (resolved && !resolved->move_into_place())) {
    std::cerr << "dump_strings: write failed\n";
    return 1;
  }
  return 0;
}

} // namespace

int main(int argc, char** argv) {
  g_redex = new RedexContext();
  // Catch exceptions so the stack unwinds and `Staged` removes its temporary
  // file.
  int rc = 1;
  try {
    rc = run(argc, argv);
  } catch (const std::exception& e) {
    std::cerr << "dump_strings: " << e.what() << "\n";
  }
  delete g_redex;
  return rc;
}
