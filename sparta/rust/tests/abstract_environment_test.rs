/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

mod abstract_environment_test {
    use sparta::datatype::AbstractDomain;
    use sparta::datatype::AbstractEnvironment;
    use sparta::datatype::DisjointUnion;
    use sparta::datatype::HashMapAbstractEnvironment;
    use sparta::datatype::HashSetAbstractDomain;
    use sparta::datatype::PatriciaTreeMapAbstractEnvironment;

    type Domain = HashSetAbstractDomain<String>;

    fn build_domain<const N: usize>(arr: [&str; N]) -> Domain {
        arr.iter().map(|str| str.to_string()).collect()
    }

    #[test]
    fn test_hmae_lattice_operations() {
        type Environment = HashMapAbstractEnvironment<String, Domain>;

        assert!(Environment::top().leq(&Environment::top()));
        assert!(!Environment::top().leq(&Environment::bottom()));
        assert!(Environment::bottom().leq(&Environment::top()));
        assert!(Environment::bottom().leq(&Environment::bottom()));

        assert!(Environment::bottom() == Environment::bottom());
        assert!(Environment::top() == Environment::top());
        assert!(Environment::bottom() != Environment::top());

        let mut e1 = Environment::top();
        e1.set("v1".to_owned(), build_domain(["a", "b"]));
        e1.set("v2".to_owned(), build_domain(["c"]));
        e1.set("v3".to_owned(), build_domain(["d", "e", "f"]));
        e1.set("v4".to_owned(), build_domain(["a", "f"]));
        assert_eq!(e1.len(), 4);

        let mut e2 = Environment::top();
        e2.set("v0".to_owned(), build_domain(["c", "f"]));
        e2.set("v2".to_owned(), build_domain(["c", "d"]));
        e2.set("v3".to_owned(), build_domain(["d", "e", "g", "h"]));
        assert_eq!(e2.len(), 3);

        let mut e3 = Environment::top();
        e3.set("v0".to_owned(), build_domain(["c", "d"]));
        e3.set("v2".to_owned(), Domain::bottom());
        e3.set("v3".to_owned(), build_domain(["a", "f", "g"]));
        assert!(e3.is_bottom());

        assert!(Environment::bottom().leq(&e1));
        assert!(!e1.leq(&Environment::bottom()));
        assert!(!Environment::top().leq(&e1));
        assert!(e1.leq(&Environment::top()));
        assert!(!e1.leq(&e2));
        assert!(!e2.leq(&e1));

        assert!(e1 == e1);
        assert!(e1 != e2);

        let join = e1.clone().join(e2.clone());
        assert!(e1.leq(&join));
        assert!(e2.leq(&join));
        assert_eq!(join.len(), 2);
        assert!(*join.get(&("v2".to_string())) == build_domain(["c", "d"]));
        assert!(*join.get(&("v3".to_string())) == build_domain(["d", "e", "f", "g", "h"]));

        assert!(*join.get(&("v4".to_string())) == Domain::top());

        assert!(e1.clone().join(Environment::top()).is_top());
        assert!(e1.clone().join(Environment::bottom()) == (e1));

        let meet = e1.clone().meet(e2.clone());
        assert!(meet.leq(&e1));
        assert!(meet.leq(&e2));
        assert_eq!(meet.len(), 5);

        assert!(*meet.get(&("v2".to_string())) == build_domain(["c"]));
        assert!(*meet.get(&("v3".to_string())) == build_domain(["d", "e"]));

        assert!(e1.clone().meet(Environment::bottom()).is_bottom());
        assert!(e1.clone().meet(Environment::top()) == e1);
    }

    #[test]
    fn test_ptmae_lattice_operations() {
        type Environment = PatriciaTreeMapAbstractEnvironment<u32, Domain>;

        assert!(Environment::top().leq(&Environment::top()));
        assert!(!Environment::top().leq(&Environment::bottom()));
        assert!(Environment::bottom().leq(&Environment::top()));
        assert!(Environment::bottom().leq(&Environment::bottom()));

        assert!(Environment::bottom() == Environment::bottom());
        assert!(Environment::top() == Environment::top());
        assert!(Environment::bottom() != Environment::top());

        let mut e1 = Environment::top();
        e1.set(1, build_domain(["a", "b"]));
        e1.set(2, build_domain(["c"]));
        e1.set(3, build_domain(["d", "e", "f"]));
        e1.set(4, build_domain(["a", "f"]));
        assert_eq!(e1.len(), 4);

        let mut e2 = Environment::top();
        e2.set(0, build_domain(["c", "f"]));
        e2.set(2, build_domain(["c", "d"]));
        e2.set(3, build_domain(["d", "e", "g", "h"]));
        assert_eq!(e2.len(), 3);

        let mut e3 = Environment::top();
        e3.set(0, build_domain(["c", "d"]));
        e3.set(2, Domain::bottom());
        e3.set(3, build_domain(["a", "f", "g"]));
        assert!(e3.is_bottom());

        assert!(Environment::bottom().leq(&e1));
        assert!(!e1.leq(&Environment::bottom()));
        assert!(!Environment::top().leq(&e1));
        assert!(e1.leq(&Environment::top()));
        assert!(!e1.leq(&e2));
        assert!(!e2.leq(&e1));

        assert!(e1 == e1);
        assert!(e1 != e2);

        let join = e1.clone().join(e2.clone());
        assert!(e1.leq(&join));
        assert!(e2.leq(&join));
        assert_eq!(join.len(), 2);
        assert!(!join.is_bottom());
        assert!(*join.get(&2) == build_domain(["c", "d"]));
        assert!(*join.get(&3) == build_domain(["d", "e", "f", "g", "h"]));

        assert!(*join.get(&4) == Domain::top());

        assert!(e1.clone().join(Environment::top()).is_top());
        assert!(e1.clone().join(Environment::bottom()) == (e1));

        let meet = e1.clone().meet(e2.clone());
        assert!(meet.leq(&e1));
        assert!(meet.leq(&e2));
        assert_eq!(meet.len(), 5);

        assert!(*meet.get(&2) == build_domain(["c"]));
        assert!(*meet.get(&3) == build_domain(["d", "e"]));

        assert!(e1.clone().meet(Environment::bottom()).is_bottom());
        assert!(e1.clone().meet(Environment::top()) == e1);
    }

    /// Facts of two kinds that join to top and meet to bottom.
    #[allow(dead_code)]
    #[derive(Clone, DisjointUnion, PartialEq, Eq)]
    enum IntsOrLongs {
        Ints(HashSetAbstractDomain<i32>),
        Longs(HashSetAbstractDomain<i64>),
    }

    #[test]
    fn test_ptmae_join_drops_top_bindings() {
        type Environment = PatriciaTreeMapAbstractEnvironment<u32, IntsOrLongs>;

        // A variable whose two facts join to top gets top, which the
        // environment never stores: here every variable does, so the join is
        // the top environment.
        let mut e1 = Environment::top();
        e1.set(1, IntsOrLongs::Ints([1].into_iter().collect()));
        let mut e2 = Environment::top();
        e2.set(1, IntsOrLongs::Longs([1].into_iter().collect()));

        let join = e1.join(e2);
        assert!(join.is_top());
        assert!(join == Environment::top());

        // When only one side of a branch drops out, the surviving side is
        // the whole result: variable 1 joins to top, variable 2 stays.
        let mut e1 = Environment::top();
        e1.set(1, IntsOrLongs::Ints([1].into_iter().collect()));
        e1.set(2, IntsOrLongs::Ints([2].into_iter().collect()));
        let mut e2 = Environment::top();
        e2.set(1, IntsOrLongs::Longs([1].into_iter().collect()));
        e2.set(2, IntsOrLongs::Ints([2, 3].into_iter().collect()));

        let mut expected = Environment::top();
        expected.set(2, IntsOrLongs::Ints([2, 3].into_iter().collect()));
        assert!(e1.join(e2) == expected);
    }

    #[test]
    fn test_ptmae_meet_to_bottom_binding_is_bottom() {
        type Environment = PatriciaTreeMapAbstractEnvironment<u32, IntsOrLongs>;

        // A variable whose two facts meet to bottom has no possible value,
        // so the whole environment is bottom.
        let mut e1 = Environment::top();
        e1.set(1, IntsOrLongs::Ints([1].into_iter().collect()));
        e1.set(2, IntsOrLongs::Ints([2].into_iter().collect()));
        let mut e2 = Environment::top();
        e2.set(1, IntsOrLongs::Longs([1].into_iter().collect()));

        let meet = e1.meet(e2);
        assert!(meet.is_bottom());
        assert!(meet == Environment::bottom());
    }

    #[test]
    fn test_ptmae_leq_uneven_branch_depths() {
        type Environment = PatriciaTreeMapAbstractEnvironment<u32, Domain>;

        // `s` maps a strict superset of the keys mapped by `t`. Their Patricia
        // trees have branch nodes at different depths, so the branch-vs-branch
        // `leq` path compares a prefix against one of its proper prefixes.
        let mut s = Environment::top();
        s.set(0, build_domain(["a"]));
        s.set(1, build_domain(["c"]));
        s.set(2, build_domain(["b"]));
        s.set(3, build_domain(["d"]));

        let mut t = Environment::top();
        t.set(0, build_domain(["a"]));
        t.set(2, build_domain(["b"]));

        // The bindings missing from `t` are implicitly Top. `s`'s extra
        // bindings are <= Top, so s <= t holds.
        assert!(s.leq(&t));
        // The bindings missing from `s` are Top, which is not <= the explicit
        // values in `t`, so t <= s does not hold.
        assert!(!t.leq(&s));
    }
}
