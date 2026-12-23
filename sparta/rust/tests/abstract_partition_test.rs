/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

mod abstract_partition_test {
    use im::HashSet;
    use sparta::datatype::AbstractDomain;
    use sparta::datatype::AbstractPartition;
    use sparta::datatype::DisjointUnion;
    use sparta::datatype::HashMapAbstractPartition;
    use sparta::datatype::HashSetAbstractDomain;
    use sparta::datatype::PatriciaTreeMapAbstractPartition;

    type Domain = HashSetAbstractDomain<String>;

    fn build_domain<const N: usize>(arr: [&str; N]) -> Domain {
        arr.iter().map(|str| str.to_string()).collect()
    }

    #[test]
    fn test_hmap_lattice_operations() {
        type Partition = HashMapAbstractPartition<String, Domain>;

        assert!(Partition::top().leq(&Partition::top()));
        assert!(!Partition::top().leq(&Partition::bottom()));
        assert!(Partition::bottom().leq(&Partition::top()));
        assert!(Partition::bottom().leq(&Partition::bottom()));

        assert!(Partition::bottom() == Partition::bottom());
        assert!(Partition::top() == Partition::top());
        assert!(Partition::bottom() != Partition::top());

        let mut p1 = Partition::bottom();
        p1.set("v1".to_owned(), build_domain(["a", "b"]));
        p1.set("v2".to_owned(), build_domain(["c"]));
        p1.set("v3".to_owned(), build_domain(["d", "e", "f"]));
        p1.set("v4".to_owned(), build_domain(["a", "f"]));
        assert_eq!(p1.len(), 4);

        let mut p2 = Partition::bottom();
        p2.set("v0".to_owned(), build_domain(["c", "f"]));
        p2.set("v2".to_owned(), build_domain(["c", "d"]));
        p2.set("v3".to_owned(), build_domain(["d", "e", "g", "h"]));
        assert_eq!(p2.len(), 3);

        assert!(Partition::bottom().leq(&p1));
        assert!(!p1.leq(&Partition::bottom()));
        assert!(!Partition::top().leq(&p1));
        assert!(p1.leq(&Partition::top()));
        assert!(!p1.leq(&p2));
        assert!(!p2.leq(&p1));

        assert!(p1 == p1);
        assert!(p1 != p2);

        let join = p1.clone().join(p2.clone());
        assert!(p1.leq(&join));
        assert!(p2.leq(&join));
        assert_eq!(join.len(), 5);
        assert!(join.get(&("v0".to_string())) == p2.get(&("v0".to_string())));
        assert!(join.get(&("v1".to_string())) == p1.get(&("v1".to_string())));

        assert!(
            join.get(&("v2".to_string())).set()
                == &HashSet::from(vec!["c".to_string(), "d".to_string()])
        );
        assert!(
            join.get(&("v3".to_string())).set()
                == &HashSet::from(vec![
                    "d".to_string(),
                    "e".to_string(),
                    "f".to_string(),
                    "g".to_string(),
                    "h".to_string()
                ])
        );

        assert!(join.get(&("v4".to_string())) == p1.get(&("v4".to_string())));

        assert!(p1.clone().join(Partition::top()).is_top());
        assert!(p1.clone().join(Partition::bottom()) == (p1));

        let meet = p1.clone().meet(p2.clone());
        assert!(meet.leq(&p1));
        assert!(meet.leq(&p2));
        assert_eq!(meet.len(), 2);

        assert!(meet.get(&("v2".to_string())).set() == &HashSet::from(vec!["c".to_string()]));
        assert!(
            meet.get(&("v3".to_string())).set()
                == &HashSet::from(vec!["d".to_string(), "e".to_string()])
        );

        assert!(p1.clone().meet(Partition::bottom()).is_bottom());
        assert!(p1.clone().meet(Partition::top()) == p1);
    }

    #[test]
    fn test_ptmap_lattice_operations() {
        type Partition = PatriciaTreeMapAbstractPartition<u32, Domain>;

        assert!(Partition::top().leq(&Partition::top()));
        assert!(!Partition::top().leq(&Partition::bottom()));
        assert!(Partition::bottom().leq(&Partition::top()));
        assert!(Partition::bottom().leq(&Partition::bottom()));

        assert!(Partition::bottom() == Partition::bottom());
        assert!(Partition::top() == Partition::top());
        assert!(Partition::bottom() != Partition::top());

        let mut p1 = Partition::bottom();
        p1.set(1, build_domain(["a", "b"]));
        p1.set(2, build_domain(["c"]));
        p1.set(3, build_domain(["d", "e", "f"]));
        p1.set(4, build_domain(["a", "f"]));
        assert_eq!(p1.len(), 4);

        let mut p2 = Partition::bottom();
        p2.set(0, build_domain(["c", "f"]));
        p2.set(2, build_domain(["c", "d"]));
        p2.set(3, build_domain(["d", "e", "g", "h"]));
        assert_eq!(p2.len(), 3);

        assert!(Partition::bottom().leq(&p1));
        assert!(!p1.leq(&Partition::bottom()));
        assert!(!Partition::top().leq(&p1));
        assert!(p1.leq(&Partition::top()));
        assert!(!p1.leq(&p2));
        assert!(!p2.leq(&p1));

        assert!(p1 == p1);
        assert!(p1 != p2);

        let join = p1.clone().join(p2.clone());
        assert!(p1.leq(&join));
        assert!(p2.leq(&join));
        assert_eq!(join.len(), 5);
        assert!(join.get(&0) == p2.get(&0));
        assert!(join.get(&1) == p1.get(&1));

        assert!(join.get(&2).set() == &HashSet::from(vec!["c".to_string(), "d".to_string()]));
        assert!(
            join.get(&3).set()
                == &HashSet::from(vec![
                    "d".to_string(),
                    "e".to_string(),
                    "f".to_string(),
                    "g".to_string(),
                    "h".to_string()
                ])
        );

        assert!(join.get(&4) == p1.get(&4));

        assert!(p1.clone().join(Partition::top()).is_top());
        assert!(p1.clone().join(Partition::bottom()) == (p1));

        let meet = p1.clone().meet(p2.clone());
        assert!(meet.leq(&p1));
        assert!(meet.leq(&p2));
        assert_eq!(meet.len(), 2);

        assert!(meet.get(&2).set() == &HashSet::from(vec!["c".to_string()]));
        assert!(meet.get(&3).set() == &HashSet::from(vec!["d".to_string(), "e".to_string()]));

        assert!(p1.clone().meet(Partition::bottom()).is_bottom());
        assert!(p1.clone().meet(Partition::top()) == p1);
    }

    /// Facts of two kinds that meet to bottom.
    #[allow(dead_code)]
    #[derive(Clone, DisjointUnion, PartialEq, Eq)]
    enum IntsOrLongs {
        Ints(HashSetAbstractDomain<i32>),
        Longs(HashSetAbstractDomain<i64>),
    }

    #[test]
    fn test_ptmap_meet_drops_bottom_bindings() {
        type Partition = PatriciaTreeMapAbstractPartition<u32, IntsOrLongs>;

        // A label whose two facts meet to bottom gets bottom, which the
        // partition never stores: here every label does, so the meet is the
        // bottom partition.
        let mut p1 = Partition::bottom();
        p1.set(1, IntsOrLongs::Ints([1].into_iter().collect()));
        let mut p2 = Partition::bottom();
        p2.set(1, IntsOrLongs::Longs([1].into_iter().collect()));

        let meet = p1.meet(p2);
        assert!(meet.is_bottom());
        assert!(meet == Partition::bottom());

        // When only one side of a branch drops out, the surviving side is
        // the whole result: label 1 meets to bottom, label 2 stays.
        let mut p1 = Partition::bottom();
        p1.set(1, IntsOrLongs::Ints([1].into_iter().collect()));
        p1.set(2, IntsOrLongs::Ints([2, 3].into_iter().collect()));
        let mut p2 = Partition::bottom();
        p2.set(1, IntsOrLongs::Longs([1].into_iter().collect()));
        p2.set(2, IntsOrLongs::Ints([2].into_iter().collect()));

        let mut expected = Partition::bottom();
        expected.set(2, IntsOrLongs::Ints([2].into_iter().collect()));
        assert!(p1.meet(p2) == expected);
    }

    #[test]
    fn test_ptmap_leq_uneven_branch_depths() {
        type Partition = PatriciaTreeMapAbstractPartition<u32, Domain>;

        // `s` maps a strict subset of the keys mapped by `t`. Their Patricia
        // trees have branch nodes at different depths, so the branch-vs-branch
        // `leq` path compares a prefix against one of its proper prefixes.
        let mut s = Partition::bottom();
        s.set(0, build_domain(["a"]));
        s.set(2, build_domain(["b"]));

        let mut t = Partition::bottom();
        t.set(0, build_domain(["a"]));
        t.set(1, build_domain(["c"]));
        t.set(2, build_domain(["b"]));
        t.set(3, build_domain(["d"]));

        // The bindings missing from `s` are implicitly Bottom, which is <= any
        // value, so s <= t holds even though t has extra bindings.
        assert!(s.leq(&t));
        // The extra bindings in `t` are not <= Bottom, so t <= s does not hold.
        assert!(!t.leq(&s));
    }
}
