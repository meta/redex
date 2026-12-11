# Cold-region outlining

> **What this is.** How `MethodSplittingPass` moves rarely run code out of the
> middle of a method that ART compiles, and why it is built the way it is.
>
> Every statement names the function that enforces it. Production code does
> not point back at this document.

---

## What it does

Take a method that ART compiles because the app's baseline profile marks it
hot, with an error path that almost never runs:

```java
int parse(String s) {
  int n = s.length();
  if (n == 0) {                       // hardly ever true
    log("empty input: " + s);         // cold code
    n = DEFAULT_LENGTH;
  }
  return n * 2;                       // hot again
}
```

The cold code costs compiled size every time `parse` is compiled. Method
splitting has always been able to move the *end* of a method into a new method
(a suffix split: the code from some block to the method's returns), but the
cold block above is in the middle: after it, control goes back to hot code.
Cold-region outlining moves such code into a new method and leaves a call in
its place:

```java
int parse(String s) {
  int n = s.length();
  if (n == 0) {
    n = parse$split$0(s);             // the cold code, moved
  }
  return n * 2;
}
```

Terms used throughout:

- The **host** is the method the cold code moves out of; the **split** is the
  new private static method in the host's class that holds it
  (`make_split_method`, MethodSplitter.cpp).
- A **region** is the cold code that one split takes: blocks of the host that
  control enters at one block only, the region's **head**. The head is a cold
  block that hot code jumps to.
- The **continuation** is the block where the host resumes after the call.
  The code calls it the rejoin (`SingleExit::rejoin`, MethodClosures.h).
- The **call block** is what the host keeps in the region's place: it calls the
  split, stores the split's results into the host's registers, and jumps to
  the continuation. The code calls it the launchpad (`make_launchpad`,
  `SplitMethod::apply_code_changes`, MethodSplitter.cpp).
- A **result** is a value the region computes that the host reads afterwards
  (`n` above); the code calls the results' registers `live_outs`
  (`RegionInfo`, MethodClosures.h). An **argument** is a host value the split
  reads (`s` above).
- The code calls a candidate, a region or a suffix that might be split, a
  closure (`Closure`, MethodClosures.h).
- Every refused candidate is counted under a named reason (`CandidateFate`,
  MethodClosures.h), shown in parentheses below: `Discovery_...` while regions
  are found, `Scoring_...` and `Evaluation_...` while they are sized, typed and
  priced, and `Selection_...` and `Emission_...` later. The pass reports each as
  a metric, such as `region_discovery_return`.

A region may also have several continuations: the split then returns the
index of the one control leaves to, and the call block branches on it (see
"Regions with several continuations"). Several cold cases of one `switch` can
share one split (see "Several cold cases of one switch").

The feature is off unless `enable_region_splitting` is set. Each capability
under it is a flag of its own, on by default (`Config`, MethodSplittingConfig.h;
see "Configuration").

## Where the saving comes from

Method splitting labels each split by the hotness around it (`HotSplitKind`,
MethodClosures.h): a `Hot` split moves code that ran, and ART keeps compiling
it; a `HotCold` split moves cold code that hot code jumps to; a `Cold` split
moves code that no hot code reaches.

The split lives in the host's class and dex (`SplitMethod::add_to_target`);
method splitting moves no method between dex files. The saving is compiled
code, through the baseline profile:

- A region split is always of kind `HotSplitKind::HotCold`: its head has a hot
  predecessor and its own blocks are cold (`classify_region_hot_split_kind`,
  SplittableClosures.cpp; `floors_for` asserts it).
- Only `Hot` splits are recorded in `concurrent_new_hot_split_methods` and get
  profile entries derived for them (`derive_hot_split_profiles`,
  MethodSplitter.cpp). A `HotCold` split gets none, so dex2oat does not compile
  it ahead of time.
- When the host is compiled, the region's code leaves the compiled host. The
  number that measures it is `ArtProfileWriterPass`'s
  `profile_default_compiled_code_units_cold`: the code units of compiled
  methods that sit in blocks the profile shows never ran.

The call block itself is compiled code added back to the host, and the cost
model charges it (see "Cost model"). When the block it stands for has a
SourceBlock, the call block gets a copy with the value 0 (`make_synthetic_sb`),
so the profile counts it as compiled cold code too; without one it gets none,
and `ArtProfileWriterPass` counts its code as unknown.

`InterDexReshufflePass`, which can shrink the startup dex, is a separate
mechanism that this work does not use: it moves whole classes, and the split
stays in its host's class.

## What "cold" means

A block is hot when its first SourceBlock has a nonzero value in any profiled
interaction; a block with no SourceBlock, or with no value, counts as cold
(`is_hot`, ReducedControlFlow.cpp). This is the convention of the whole pass:
suffix splits read hotness through the same function. It is not "cold at
startup": a block that does not run at startup but runs in another profiled
interaction is hot.

Two other parts of Redex read missing data the opposite way, as "may have
run": `ArtProfileWriterPass` counts such a block's code units as unknown, not
cold, and method splitting's own `may_have_run` (MethodSplitter.cpp) keeps
their counts when it copies them.

With `region_hot_loop_interior` on, discovery asks each block; with it off, it
asks the node of the reduced graph (the method with each loop collapsed into
one node; see "Finding regions"), which is hot when any of its blocks is
(`block_is_hot` in `RegionStrategy::discover`, MethodClosures.cpp).

## Finding regions

`RegionStrategy::discover` (MethodClosures.cpp) finds region candidates in each
method that is not marked `no_optimizations`. The real control-flow graph's
edges decide a region's way in, its exits and its blocks. The reduced graph
(`ReducedControlFlowGraph`), in which each loop is one node, decides which
blocks are taken together and, with `region_hot_loop_interior` off, which
blocks are hot and which block is a whole loop's head.

### Blocks a region may not hold

`region_block_refusal`, inside `RegionStrategy::discover`, refuses a block for
a reason the code names (`BlockRefusal`, MethodClosures.h):

- a hot block;
- the method's entry block;
- a block that ends in a `return` (a block that ends in an `if` or a `switch`
  may join; growth checks each of its targets);
- a block that is entered while a monitor is held, or that itself holds a
  `monitor-enter` or `monitor-exit`. This is conservative: it also refuses a
  self-contained `synchronized` block;
- in a constructor or class initializer, a block that writes a final field of
  its own class (`get_blocks_with_final_field_puts`);
- the synthetic exit block. `calculate_exit_block` makes one when a method ends
  in more than one place: two `return`s, a `throw` no handler in the method
  catches, or a loop with no way out. It holds no code and does not survive a
  CFG rebuild (`is_ghost_exit_block`, MethodClosures.h);
- with `region_try_with_handler` off: a block with a throw edge in or out, and a
  catch handler (a block that starts with `move-exception`).

A terminal block ending in an uncaught `throw` has an edge to the synthetic
exit, which no region may reach, when the method has another exit. When that
`throw` is the method's only exit, there is no synthetic exit: the throw block
is the exit itself, and a region with several exits may take it in (see
"Emission": the split gets an exit block of its own).

Constructing an object never refuses a block: a region may hold
`new Foo()` whole, including what constructor inlining leaves behind,
`new-instance Sub` followed by `invoke-direct Base.<init>` (see "Objects whose
constructor has not run").

### Loops

A loop is either taken whole or block by block (`RegionUnits`, RegionGrowth.h).
The code calls what is taken at once a *unit*: a single block, or a whole loop.

- A loop of two or more blocks whose blocks a region may all take is one
  unit. It joins a region whole, and only with `region_cyclic` on
  (`RegionUnits::node_admission`). A block that jumps to itself is an ordinary
  single-block unit, whatever the flag.
- With `region_hot_loop_interior` on, a loop that holds a block no region may
  take, such as a hot loop with a cold branch, is not one unit: each of its
  blocks is a unit of its own. A region may then take some blocks of the loop.
  The loop's back edge stays in the host, which calls the split on every
  iteration that enters the region. What makes this correct is that the
  region keeps a single head, not that it holds whole loops.
- Whichever way it is grown, a region holds a cycle through two or more blocks
  only with `region_cyclic` on (`has_multi_block_cycle`, checked by `walk_to`
  and `select_multi_exit`). A block that jumps to itself is not such a cycle.
- A loop entered at more than one block is never a head, because no single
  block can be the target of the call block's jump
  (`Discovery_IrreducibleCycle`). A region that starts elsewhere may still take
  it whole.

A region's membership is always a set of real blocks (`Closure::cfg_blocks`),
never a set of loop nodes; typing, sizing and selection all read the blocks.

### Heads

A head is a cold unit with a hot predecessor of its own: one head for a loop
taken whole (its one entry block), and one per cold block with a hot
predecessor otherwise (`hot_fed`). A head may not start with `move-result*` or
`move-exception` (`Discovery_ResultReadingHead`): a jump into it would skip the
instruction whose result it reads, and only a throw may enter a catch handler.

### Regions with one continuation

From each head, `grow_to_rejoin` (RegionGrowth.cpp) collects the units
reachable from the head without passing the continuation. The first
continuation is the head's nearest post-dominator outside its own unit: the
first block every path from the head passes through. It must be a block
control may land on (`is_legal_boundary`): not the synthetic exit, and not a
block that starts with `move-result*` or `move-exception`, because the
instruction it reads would move into the split (`can_be_region_boundary`,
MethodClosures.h).

When the continuation is itself a block a region may take, such as a cold
`cleanup()` after a cold `if`/`else`, the region may take it too and end at the
next post-dominator, and so on until a block it may not take (usually hot
code). Each continuation on that walk that is a legal boundary gives a
candidate of its own, farthest first (`is_legal_cut` also requires that the
region up to it has a single entry). A farther continuation can rescue a
region that a nearer one refuses: a value read after the near one may no longer
be read after the far one.

`walk_to` refuses a region when it reaches a block no region may take before
the continuation (`Discovery_LeavesBeforeRejoin`), when a block other than the
head has a predecessor outside the region (`has_single_entry`,
`Discovery_SecondEntry`), when a unit holds the continuation, when a throw
edge crosses the region's boundary (`throw_edge_crosses`,
`Discovery_ThrowEscapes`), and when it holds a cycle `region_cyclic` does not
allow. `grow_to_rejoin` (the code's name for a continuation is rejoin) then
refuses a region with more results than a split
can return (`max_marshalable_live_outs`, `Discovery_TooManyLiveOuts`). These
checks, not the walk's stopping points, are what make the collected blocks a
region.

Post-dominators come from `dominators::SimpleFastPostDominators` (Dominators.h).

### Regions with several continuations

With `region_multiple_exits` on, `grow_maximal_region` (RegionGrowth.cpp) also
takes every unit the head reaches that a region may take, then shrinks the
result to the largest part that only the head enters and that no throw edge
crosses, dropping whole units. Every outside block a member jumps or falls to is
then a continuation. `select_multi_exit` accepts it when there are 2 to
`max_region_exits` continuations, all legal boundaries, it holds a cycle only if
allowed, and no value the region defines is read at or after any of them. The
split's only result is the index of the continuation control leaves to, so such
a region returns no other value.

A head that gives a region with several continuations also gives its regions
with one continuation, and they all compete in selection: the index, the
branch on it and the arguments of the extra blocks can cost more than those
blocks save.

### Try blocks

With `region_try_with_handler` on (the default), the per-block throw-edge
refusal is replaced by a check of the whole region (`throw_edge_crosses`): a
`try` and the handler it throws to move together or not at all. A throw edge
that leaves the region would make the host's handler see register values from
before the region, because the region wrote them in the split's frame.

## Values that cross the boundary

No value that an `unreachable` defines crosses the boundary of any split.
Redex writes `unreachable v` after a call that never returns, and only a
`throw` may use `v`, directly or through moves: `UnreachableLoweringPass`
replaces the `unreachable` with a call that creates and throws an exception,
and asserts that rule. Paths that throw the same register can share one
`throw`, so such a value meets real values there:

```
B0: if-eqz v0 -> B2
B1: invoke-static Foo.fail()V
    unreachable v1           ; goto B3
B2: invoke-static Foo.make()
    move-result-object v1    ; goto B3
B3: throw v1
```

A region {B0, B1, B2} that ends at B3 would return `v1`, and a split that
starts at B3 would take `v1` as an argument. Both are refused
(`Evaluation_LiveOutUnreachable`, `Evaluation_LiveInUnreachable`), suffix
splits included.

### Arguments

A value defined before the region that the region neither reads nor writes,
but code after it reads, needs no argument: the call does not change the
host's registers. A value the region reads is an argument. The registers live
at the head, though, include every register the code after the region reads,
so `evaluate_candidate` (SplittableClosures.cpp) keeps only those the split
needs: registers its blocks read, its results, and for a switch group the
switch's selector. A result that some path through the region leaves unwritten
stays an argument, so that path returns the old value. More than
`max_live_in` arguments refuse the region.

An argument whose only definition is a constant is not passed: the split
recreates the constant at its entry (`ClosureArgument` with no type;
`create_split_entry_block`).

What the call passes comes from one query, `passed_defs`
(SplittableClosures.cpp), which every split uses: the definitions that reach
the split's first instruction from outside the moved blocks, their values, and
the definitions in the moved blocks that come back to it through the host (as
when a host loop runs through those blocks), whose values the split returns. Each other argument gets a declared
parameter type (`region_parameter_type`). The type must hold every value the
call passes and satisfy every use in the split. A region's parameter is
declared from everything that reaches its head in the original method
(`supply_at`), not only from what the call passes: inside the split, it merges
with what the region's own back edges bring to the head.

- **Integers** keep the type of the value passed, never wider
  (`art::declare_parameter_preferring_supply`, OutlinerTypeAnalysis). A `char`
  the split hands back unchanged then comes back as a `char`. A value defined
  only by constants gets the widest type its uses accept.
- **Objects** take the class or array type the host holds, when that is narrower
  than the widest type the uses accept, provably fits them, holds every value
  passed and can be referenced from the split's dex. Example: `View v = anchor;
  if (debug) { Tracker.last = v; ... }` gives a `View` parameter, not `Object`,
  so a `v` handed back unchanged is still a `View`.

"Holds every value passed" is one shared rule, `art::accepts_argument`
(OutlinerTypeAnalysis.h). Where paths meet, ART's verifier merges the values'
types two at a time, in an order of its own. For the small integer types the
result depends on that order: a `boolean` and the constant 2 merge to `byte`,
which a `char` then makes `int`; if the `char` and the 2 merge first, and then
the `boolean`, the result is `char`. So `accepts_argument` checks every order.
Arrays of an interface depend on the order too: `A[]` and `B[]`, where `A` and
`B` implement `I`, merge to `Object[]`, which an `I[]` parameter refuses. A
parameter that is an array of an interface, or of a class Redex cannot see,
therefore holds only values of exactly its type, or null. Every other type
merges the same way in any order, so the right kind of value is enough. A
register that is 32-bit on one path and 64-bit on another holds no value any
parameter accepts.

Suffix splits check every parameter by the same rule. Their parameters are
declared from what the uses accept, and that need not hold what the call
passes: ART accepts an `int` at the `return` of a `char` method, and when a
loop's back edge moves into the split, the call passes fewer values than reach
the loop header. The instruction-sequence outliner applies the check too,
defensively: its call sites pass the values ART verified the uses against.

Every type the analysis reads from an array register follows ART's merge too:
the register's own value, what an `array-length` or `aget` on it requires, and
what an `aget-object` reads from it (`OutlinerTypeAnalysis::array_type_at`).
Redex's type inference joins an `A[]` and a `B[]` whose classes share only an
interface `I` to `I[]`; such an array has no type here, and the candidate is
refused.

### Results: how they come back

How a region returns its results (`plan_region_return`, RegionPlan.cpp):

| results | how | what the call block adds to the host | flag |
|---|---|---|---|
| none | split returns `void` | the call and the jump | -- |
| one | split returns it | a `move-result` | -- |
| one `long`/`double` | `return-wide` | a `move-result-wide` | `region_wide_result` |
| 2 or more, each of which may be stored back as an `int` (see "Results: their types"), or all `float` | `int[]` / `float[]` | an `aget` each | `region_multi_primitive_array` |
| 2 or more, all `long` or all `double` | `long[]` / `double[]` | an `aget-wide` each | `region_multi_wide_array` |
| 2 or more, all references | `Object[]` | an `aget` each, and a `check-cast` unless the type is `Object` | `region_multi_object_array` |
| 2 or more, any other mix without `long`/`double` | `Object[]`, primitives boxed (`Integer.valueOf` ...) | an `aget`, a cast and an unbox call each | `region_multi_boxed_array` |

At most `max_region_outputs` results come back in an array; with every array
flag off, at most one (`max_marshalable_live_outs`). A mix that holds a `long`
or `double` and anything else has no row, because boxing has no wide path, and
is refused (`Evaluation_NoReturnTier`). When a row's flag is off, the region is
refused rather than tried with a costlier row. A `boolean`, `byte`, `char` or
`short` result goes into an `int[]` only when storing it back as an `int` is
allowed (see below); otherwise it is boxed. A wide value counts once among the
results and is named by its first register.

The split's return type is `void`, the result's type, the array type, or
`int` for the index of a region with several continuations
(`RegionPlan::split_rtype`). No new class is ever created to hold results: it
would cost a class load, field references and a class initializer.

### Results: their types

`type_region_live_out` (SplittableClosures.cpp) types each result from what
the region can leave in its register: its own writes, seen through copies
(`RegionReachingDefs`), and the values it was passed and may hand back
unchanged (`region_live_out_supply`). Any value it cannot type refuses the
region.

The call block stores each result back into its host register, which then has
exactly the type stored. The code after the region, and later splits of the
same method, were checked against the original method's types, so the stored
type may not widen the register:

- **Integers.** The call block stores the closest common type of the types the
  value can have when that widens no register outside the region and every use
  after it accepts it. Otherwise it stores the narrowest small integer type that
  holds the value, widens no register and passes every use
  (`integral_write_back_type`). So a constant may be stored as another type: 65
  that later meets a `char` is stored back as `char`, not `byte`. With no such
  type the region is refused, for example for a constant in [128, 32767] that
  meets a `short` on one path and a `char` on another. An `int[]` may carry the
  result only when `int` is one of the admissible types. The exception to
  "widens no register" is a register that only constants reached in the original
  method: ART typed it by their values, so only the uses after it bound the
  stored type, which may then be wider.
- **References.** The type is the closest common type of what can reach the
  register, when every merge order ends at it: for an `A[]` and a `B[]` whose
  classes share only an interface `I`, Redex's join is `I[]` but ART's merge is
  `Object[]`, so the result gets no type and the region is refused
  (`art::Value::exact`). A result that provably fails a later use refuses the region
  (`art::provably_unassignable`); only the uses the region's own writes reach
  count (`demand_of_uses`). It may also not be wider than the register's type at
  the continuation in the original method, unless that type is `Object` or an
  interface, which ART treats alike. When type inference cannot name that type,
  because a class that reaches the register has no definition, the type of one
  of the values that reach it must hold the result, by the same rule
  (`art::Value::some_reference_holds`). An `Object[]` element is cast back to
  this type, which the host's class must be allowed to name
  (`Evaluation_CastTargetInaccessible`), and the type must load from the split's
  dex on the app's oldest supported Android version
  (`Evaluation_LiveOutTypeIllegal`).
- **Floating point and wide values** take the type that type inference gives
  the register.

Each stored result must also keep one kind of register over its whole live
range: the call block's write, the reads it reaches and the other writes that
reach those reads (`reg_class_sound`). An object written on a path that skips
the region and meets the result at a read refuses the region
(`Evaluation_RegisterClass`). For a `long` or `double`, code outside the region
may not read either register of the pair on its own, overwrite only the second
one before the pair's last read, or use a neighbouring pair that shares a
register.

Inside a hot loop, a result stored back can come around the loop into the
split's own parameter on the next iteration. Its type must then also fit that
parameter, merged with whatever else reaches it (`Reentry`,
`parameters_hold_write_backs`). This check is safe but stricter than needed
(a `TODO` in `evaluate_candidate` records that).

### Caught exceptions

The value a handler catches has the type of the closest common superclass of
its catch types, as in ART (`type_inference::caught_exception_type`), and is
unknown when Redex cannot compute it, for example when a catch type has no
definition. A region whose result or parameter would need that unknown type is
refused.

### Objects whose constructor has not run

Java's `new Foo(x)` is two instructions: `new-instance` allocates the object
and `invoke-direct Foo.<init>` runs its constructor. In between, the object is
*uninitialized*, and ART refuses to pass it to a method or return it. One rule
covers this: no uninitialized object crosses a split's boundary, in either
direction.

- `uninitialized_objects::get_uninitialized_object_environments`
  (libredex/UninitializedObjects) tells whether a register may hold such an
  object. A constructor call initializes the object in every register that
  holds it; a register that holds different objects on two incoming paths
  stays "may be uninitialized"; and in the handler of a constructor call that
  threw, the object is still uninitialized.
- An argument that may be uninitialized refuses the split, for every kind of
  split (`Evaluation_LiveInUninitialized`). A result that may be uninitialized
  refuses the region too (`Evaluation_LiveOutUninitialized`).
- In a constructor, a region may move cold code that runs before `super(...)`:
  the split returns into the constructor, which then calls the superclass
  constructor itself. A suffix split there is refused while `this` may be
  uninitialized (`Evaluation_ReceiverUninitialized`), because its call block
  would return from the constructor.
- Construction itself moves freely, and an object the region constructs and
  initializes may be one of its results. The type check every split gets at
  emission applies the constructor rule `PassManager` applies to every method
  (`IRTypeChecker::relaxed_init_check`): from API 21 on, ART lets a superclass's
  `<init>` initialize a `new-instance`, which is what constructor inlining
  leaves in a host, as L15 allows.

The instruction-sequence outliner uses the same analysis.

## Several cold cases of one switch

Each cold case of a `switch` can be a region of its own, but each split costs
`net_cu_method_metadata` (28 code units) of method overhead plus a call block.
A **switch group** puts several cases into one split, which starts with a copy
of the `switch` over the cases it takes (`score_region_candidates`,
SplittableClosures.cpp; `create_region_split`, MethodSplitter.cpp).

- With `region_aggregation`, cases that continue at the same block and have the
  same result register (at most one result) form a group. Their results are
  typed together, like the arms of one branch, and the split returns the closest
  common type of their types. One call block serves all of them.
- With `region_aggregation_different_rejoin` (which needs
  `region_aggregation`), cases with no result may continue at different
  blocks. The host gets one call block per distinct continuation. A case that
  falls through into another grouped case continues where that case continues
  (`fan_continuations`, RegionPlan.cpp). A case can start several candidate
  regions that end at successively later blocks; a group takes each case
  once, using its largest.
- A group is scored from its cases sorted by head id; when a size floor refuses
  it, cases are dropped from the end while at least two remain. A region with
  several results, or with several continuations, never joins a group.

The host's switch is edited as `HostSwitchEdit` says: when the group continues
at one block and takes the default case, the other grouped keys are deleted, so
they fall to the default, which now leads to the call block; otherwise each
grouped edge is pointed at its call block (`edit_host_switch`). The split's
copy keeps only the grouped keys (`strip_dispatcher`); a default it does not
take leads to a `return` of a zero that never runs.

Suffix splits group switch cases on their own path (`get_scored_closures`),
which never takes a region.

## Cost model

Every region is admitted, and ranked, by one number per candidate
(`split_net_saving`, SplitNetSaving.cpp):

```
net = W * (saved - added_compiled) - dex_added        W = net_oat_weight (5.5)
admit when net > 0
```

There is no acceptance ratio and no averaging: a region that loses is never
taken to win elsewhere (`Evaluation_NetNotPositive`).

- `saved`: the compiled cold code the split takes out of the host, counted in
  the units the profile counts compiled code in (`estimate_code_units`), plus
  what a group's edit takes out of the host's switch. It is credited only when
  the host is in the baseline profile (`host_compiled`); a region on any other
  host is refused before it is typed (`Scoring_HostUncompiled`).
- `added_compiled` (`added_ccuc` in `ClosureNetTerms`): what the call block adds
  back to the compiled host: the `invoke`, any moves a `/range` invoke needs,
  and the writes of the results. The jump back costs dex only; the compiled host
  had a jump there already.
- `dex_added`: everything the split adds to the dex: per-method overhead
  (`net_cu_method_metadata`), the call block, the parameters, the constants the
  split recreates, the split's returns, packing and unpacking an array, a
  group's copy of the switch, and every block the split copies while the host
  keeps it; less what the host's switch loses. A single instruction costs its
  dex size, with a `const` at the narrowest form its literal fits
  (`dex_code_units`). Per-method overhead, parameters and `/range` moves have
  no one instruction behind them; each is a `net_cu_*` setting, which unit
  tests take at its default.

`saved` and `added_compiled` count the code units of methods ART compiles;
`dex_added` counts code units of dex. A dex code unit is 2 bytes, and ART emits
about 11 bytes of compiled code per code unit (`net_oat_weight`'s comment,
MethodSplittingConfig.h), so counting both kinds of byte equally gives
W = 11 / 2.

What the model does not see: register allocation runs after method splitting,
so `/range` moves and the 4-bit `const` form are estimates; the returns the
split keeps depend on two later passes (see "Return sites"). Every call block
is charged one `goto` back, as DEX only; often the block the host continues
at is laid out right after the call block, which then needs none. It does not
charge any cost of breaking up the host's compiled code beyond the
instructions it counts; nobody has measured one.

### What the host keeps

One walk decides, for every kind of split, which blocks stay in the host
(`host_blocks_kept`, SplittableClosures.cpp). It starts at the method's entry
and, for a region, at every continuation, and does not follow the edges the
call block takes over: every edge into the head, or for a group only the
switch's edges into the grouped cases. A block of the split that the walk
still reaches is copied, not moved (`size_eviction`): it is charged as dex and
not credited as saved. Example (Java-like generated code), a group of
cases 1 and 2:

```
switch (c) {
  case 0: if (retry()) { rareB(c); } break;   // hot; reaches rareB without the switch
  case 1: rareA(c); break;                    // cold, grouped
  case 2: rareB(c); break;                    // cold, grouped
}
settle(c);
```

The split copies `rareB(c)`, but the host still runs it after a retry in
case 0, so it stays in the host too and is charged as copied.

A region is walked once when it is scored (`score`); a group is walked once
per set of cases tried.

### Size floors

Before the net saving, `score` applies two floors of the region's own
(`floors_for`): `min_region_evicted_code_units` (default 24), code units the
split must take out of the host, and `min_region_remaining_code_units`
(default 24), code units the host must keep, counted by the walk above. A
switch group's host loses the keys of its cases after the first only when
emission deletes them (`RegionPlan::host_switch_edit_for`); a group that
retargets its edges to the call block keeps the whole switch. They
are separate from the suffix floors: the suffix rule that a host keep 1500
code units would refuse every region of a host between 1000 and about 1524
code units. Suffix splits must also keep host
plus split under a growth ratio of the original, which selection relaxes in
steps; a region skips that ratio and is scored once.

### Return sites

The split gets one fresh return block for each block that leaves the region
and continuation it leaves to (`RegionMembers::exit_sites`,
`emit_return_block`): the edges of one block to one continuation share it,
since its return, line and SourceBlock all come from that block. Several
switch keys that leave together therefore need one return, and an `if` whose
arms both leave branches to one block. A switch group's ungrouped default gets
a return block of its own.

The model (`count_region_return_sites`) charges exactly these blocks: one
return each, plus what each builds (the index `const` of an index return, the
array of an array return). `DedupBlocksPass` and `ReduceGotosPass`, which run
after method splitting, may fold some of them or copy a lone `return` into a
block that jumps to it; the model does not predict them, so it never charges
less than the dex keeps. Tests compare the charge with the emitted split.

### Counters

`region_emitted_predicted_saved` and `region_emitted_predicted_dex_added` sum
the model's terms over emitted regions. They are not byte measurements: a
region split often replaces a suffix split that would have happened anyway.
Never compare them with a measured app-size change, and never read the code
units of emitted regions (`region_emitted_code_units`) as the saving; judge on
`profile_default_compiled_code_units_cold`.

## Selection

`to_splittable_closures` (SplittableClosures.cpp) picks a method's splits in
two steps.

1. Each candidate is evaluated on its own: its arguments, its results, its
   dex references and its net saving. Those that fail are recorded with their
   reason.
2. The survivors are ordered (`compare_selection_rank`) and kept greedily. With
   region splitting on, every candidate whose net saving was computed and is
   positive is ranked by it, ahead of every other candidate; on an equal net, a
   suffix goes first, because its call block needs no jump back and stores no
   results. Other suffix candidates are ordered by size: the one holding more
   nodes of the reduced graph first, so a candidate that contains another comes
   first. A candidate is dropped (`Selection_Displaced`) when a kept candidate
   already holds its head, when it holds the head of a kept candidate ranked by
   net saving, or when it is a region holding a switch a kept switch split edits
   (and the reverse).

Overlap is otherwise allowed and costed as copying. Only a compiled host's
candidates get a net saving: elsewhere every net would be just `-dex_added`,
which would rank the cheapest one-case split ahead of the group that takes
them all.

## Emission

`split_splittable_closures` (MethodSplitter.cpp) runs one worker per dex and
emits that dex's selected candidates one at a time, in emission order
(`CandidateOrder::Emission`): ranked as in selection, then by method, then by
descending head id, which also numbers the split names.

- **The split's body.** `create_region_split` copies the whole host
  (`clone_host_cfg`), which brings positions, SourceBlocks and `try` markers
  along, points every edge that leaves the region at a fresh return block
  (shared by one block's edges to one continuation), and deletes every other
  block. Copying alone would keep the edges to the
  continuation, so the split would run the continuation and the host would run
  it again after the call. The split's exit block is reset too: when the
  region took in the host's only exit, an uncaught `throw`, the split throws
  there but also returns, so that block is not its exit.
- **Entry and parameters.** The entry block loads each parameter into the
  register the host used, and recreates constant arguments. Register
  allocation runs later.
- **The call block.** For one region, every edge into the head goes to the
  call block. For a group, only the switch's edges into its cases change. The
  continuations are read from the host as it is at that moment
  (`resolve_live_exits`, RegionPlan.cpp): an earlier split in the same method
  may have redirected them. A region whose continuations no longer have the
  shape it was costed for is not emitted (`Emission_StaleContinuation`).
- **Profile and lines.** The call block, the return blocks and a group's copied
  switch get a copy of the SourceBlock of the block they stand for, when that
  block has one, with value 0 for every split but a `Hot` one. In the split, a
  copied block the host still runs gets its counts set to zero unless the
  split's own path may have run it (`normalize_shared_source_blocks`). Each
  return block takes the line in force where control leaves the region, when
  there is one (`exit_position`); nothing else would give a block created after
  the CFG was built a line.
- **Not inlined back.** Every split gets `set_dont_inline()`: the inlining
  passes that run later would otherwise put the cold code back.
- **A type check.** Every split, region or suffix, is type-checked as it is
  built, with the build's `ir_type_checker` settings, wherever the build
  type-checks after the pass that builds it
  (`IRTypeCheckerConfig::runs_after_pass`), and an inconsistent one stops the
  build with its name
  (`assert_type_consistent`: `IRTypeChecker` with `relaxed_init_check`,
  PassManager's constructor rule). This is an assertion, never a reason to
  refuse a candidate. Input that ART rejects can give a split that fails it.

### Dex references

A dex can hold only so many type and method references. Each candidate is
charged when it is emitted, in emission order (`account_for_added_split_method`,
SplitRefBudget.cpp): its own method reference, the types of its parameters and
return value even when primitive, every cast target, and the boxing methods
with every type their signatures name. All are checked before any is added,
so a refused candidate leaves nothing behind. The room later passes reserve is
subtracted first.

- A candidate that does not fit is refused (`Emission_DexLimit`), and later
  candidates of the dex are still tried: they may add fewer references.
- Every split adds a method reference, so once the dex has no room for one,
  every later candidate is refused, and the dex is not revisited in later
  rounds of the pass (`DexState::can_insert_method_ref`).
- `dex_limits_hit` counts each dex once, however many of its candidates are
  refused.

### Rounds

The pass splits up to `max_iteration` times, each round over the methods the
previous round changed (`split_methods_in_stores`). With
`fix_new_hot_split_registration` on, a new `Hot` split joins the hot-method set,
so later rounds treat it as the compiled method it is; it is off by default.

## Determinism

Every order that can reach the output is fixed: a region's blocks are kept in
block-id order (`RegionMembers`), results in register order, switch groups are
formed through `std::map`s keyed by block id, a region's exit edges are taken in
member order and then by target id, edge type and case key
(`RegionMembers::exit_edges`), the selection and emission orders are total
(`precedes`), split names are numbered in emission order, and the call blocks of
a switch group's continuations are made in case-key order with the default
first, each copying the SourceBlock of the first case it is made for
(`edit_host_switch`). Unordered containers are iterated only where order cannot
change the result. Editing a switch reorders its block's list of successor
edges, but that order does not reach the layout: linearization visits a block's
successors in an order derived from the edges themselves
(`get_succs_in_linearization_order`, ControlFlow.cpp).

## Configuration

`enable_region_splitting` is off by default. Every region capability is on by
default, and acts only when the master switch is on: `RegionStrategy` exists
only then. Each capability is a flag, so a config line can turn one off.
`Config::validate` enforces three dependencies when the master switch is on,
and reports each at startup: `region_aggregation_different_rejoin` needs
`region_aggregation`, an array return needs `max_region_outputs` of at least 2,
and `region_multiple_exits` needs `max_region_exits` of at least 2. Whether or
not regions are on, it requires `net_oat_weight` to be finite and positive.
`MethodSplittingConfig.h` declares every flag, cost and default;
`MethodSplittingPass.cpp` binds them.

`suffix_net_gate` and `suffix_net_gate_cold`, both off by default, apply the
same net saving to suffix splits on a compiled host. `suffix_net_gate` covers
tails that hot code jumps to (`HotCold`), and the net saving then decides for
every such tail. `suffix_net_gate_cold` covers tails no hot code reaches
(`Cold`), and the net saving decides only for a tail that its kind's normal
minimum sizes would refuse. Each lowers its kind's minimum sizes to
`min_suffix_sub_floor_split_size` (80). A suffix's
saving counts only what it takes out: a copied block the host still runs is
charged as dex (see "What the host keeps").

## Not implemented

- A region that starts at a loop entered at more than one block.
- Trying every pair of first and last block, or moving the head.
- A region with several continuations that also returns values.
- A split whose argument or result holds the value of an `unreachable` on
  some path. Control never takes that path to the boundary, so the split
  could throw there itself instead.
- Merging identical splits (through `InstructionSequenceOutliner` or
  `MethodDedupPass`).
- Splitting blocks at a region's boundary.
- A hotness test per interaction, such as "cold at startup": `is_hot` counts
  any interaction.

## Where the code lives

| File | What it holds |
|---|---|
| `opt/outliner/MethodClosures.{h,cpp}` | region discovery (`RegionStrategy`), the block checks, heads, the refusal reasons (`CandidateFate`), `RegionInfo` |
| `opt/outliner/RegionGrowth.{h,cpp}` | units, growth with one or several continuations, `is_legal_boundary` |
| `opt/outliner/RegionPlan.{h,cpp}` | how a split returns, where control goes back, `resolve_live_exits` |
| `opt/outliner/RegionReachingDefs.{h,cpp}` | which region writes reach each continuation |
| `opt/outliner/SplittableClosures.{h,cpp}` | scoring, typing, switch groups, selection, `host_blocks_kept` |
| `opt/outliner/SplitNetSaving.{h,cpp}` | the net saving (`split_net_saving`, `dex_code_units`) |
| `opt/outliner/MethodSplitter.{h,cpp}` | emission: the split, the call block, the rounds |
| `opt/outliner/SplitRefBudget.{h,cpp}` | dex reference limits (`DexState`) |
| `opt/outliner/OutlinerTypeAnalysis.{h,cpp}` | type reconstruction shared with `InstructionSequenceOutliner`, `art::accepts_argument` |
| `opt/outliner/ReducedControlFlow.{h,cpp}` | the reduced graph, `is_hot` |
| `opt/outliner/MethodSplittingConfig.h`, `MethodSplittingPass.cpp` | flags, defaults, metrics |
| `libredex/UninitializedObjects.{h,cpp}` | which registers may hold an object whose constructor has not run |
| `libredex/TypeInference.{h,cpp}` | `caught_exception_type` |
| `test/unit/MethodSplitterRegion*.cpp`, `MethodSplitterTestFixture.{h,cpp}` | region unit tests and their shared helpers |
| `test/unit/RegionGrowthTest.cpp`, `RegionPlanTest.cpp`, `RegionReachingDefsTest.cpp`, `SplitNetSavingTest.cpp`, `OutlinerTypeAnalysisTest.cpp` | the parts on hand-built inputs |
| `test/unit/MethodSplitterRandomCfg.{h,cpp}`, `MethodSplitterRegionHardeningTest.cpp` | randomly generated methods, checked for lost code, bad types and nondeterminism |
| `test/unit/ArtTypeCheck.h` | an independent model of ART's verifier that judges every split the shared helpers emit |
| `test/unit/MethodSplittingTest.cpp`, `MethodSplitterSuffixNetGateTest.cpp` | suffix splits, dex limits, the suffix net gates |
| `test/integ/MethodSplittingRegionDeterminismTest.cpp` | determinism end to end |
| `test/instr/MethodSplittingRegionsTest.java`, `MethodSplittingRegionsVerify.cpp` | split code run on a device, and a check that the splits happened |
