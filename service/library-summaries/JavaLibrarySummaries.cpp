/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "JavaLibrarySummaries.h"

namespace library_summaries {

/*
 * Classes whose methods keep every contract summarized for their supertypes.
 * Other JDK collections do not: some compare by identity (IdentityHashMap), by
 * enum class and ordinal (EnumMap, EnumSet), or by a comparator or natural
 * order (PriorityQueue, TreeMap, TreeSet); others iterate over snapshots
 * (CopyOnWriteArrayList, CopyOnWriteArraySet) or hold keys weakly
 * (WeakHashMap). HashMap's tree bins look at key classes and identity hashes
 * only to order nodes inside one bin, which never changes what a lookup finds.
 */
std::vector<std::string_view> java_modeled_classes() {
  return {
      "Ljava/util/ArrayDeque;",    "Ljava/util/ArrayList;",
      "Ljava/util/HashMap;",       "Ljava/util/HashSet;",
      "Ljava/util/LinkedHashMap;", "Ljava/util/LinkedHashSet;",
      "Ljava/util/LinkedList;",    "Ljava/util/concurrent/ConcurrentHashMap;",
  };
}

/*
 * Summaries of JDK methods, written from the Java SE API specification. The
 * escape and side-effect summaries that Redex generates from JDK bytecode say
 * which arguments escape, not what a collection holds or compares its
 * argument with, so these are written by hand. A summary of an
 * interface method states the contract the modeled classes keep; a narrower
 * contract (a modeled List never compares on add) has its own entry, which
 * `LibrarySummaries::find_virtual` prefers.
 */
std::string_view java_library_summaries() {
  return R"SUMMARIES(
; java.lang.Object
("Ljava/lang/Object;.<init>:()V" ((inert (arg #0))))

; java.lang.Iterable
("Ljava/lang/Iterable;.iterator:()Ljava/util/Iterator;" ((return (view (arg #0) (elem elem)))))

; java.util.Collection. Sets compare on add.
("Ljava/util/Collection;.add:(Ljava/lang/Object;)Z" ((insert (elem (arg #0)) (arg #1)) (compare (arg #1) (elem (arg #0)))))
("Ljava/util/Collection;.addAll:(Ljava/util/Collection;)Z" ((insert (elem (arg #0)) (elem (arg #1))) (compare (elem (arg #1)) (elem (arg #0)))))
("Ljava/util/Collection;.clear:()V" ((inert (arg #0))))
("Ljava/util/Collection;.contains:(Ljava/lang/Object;)Z" ((compare (arg #1) (elem (arg #0)))))
("Ljava/util/Collection;.containsAll:(Ljava/util/Collection;)Z" ((compare (elem (arg #1)) (elem (arg #0)))))
("Ljava/util/Collection;.hashCode:()I" ((inert (arg #0))))
("Ljava/util/Collection;.isEmpty:()Z" ((inert (arg #0))))
("Ljava/util/Collection;.iterator:()Ljava/util/Iterator;" ((return (view (arg #0) (elem elem)))))
("Ljava/util/Collection;.remove:(Ljava/lang/Object;)Z" ((compare (arg #1) (elem (arg #0)))))
; `removeAll` and `retainAll` may compare elements of the two collections.
; They call the argument's `contains` or the receiver's `remove`, which compare
; by `equals` on modeled collections. What an unmodeled argument holds is
; unknown anyway.
("Ljava/util/Collection;.removeAll:(Ljava/util/Collection;)Z" ((compare (elem (arg #1)) (elem (arg #0)))))
("Ljava/util/Collection;.retainAll:(Ljava/util/Collection;)Z" ((compare (elem (arg #1)) (elem (arg #0)))))
("Ljava/util/Collection;.size:()I" ((inert (arg #0))))
("Ljava/util/Collection;.toArray:()[Ljava/lang/Object;" ((return (fresh (array (elem (arg #0)))))))
("Ljava/util/Collection;.toArray:([Ljava/lang/Object;)[Ljava/lang/Object;" ((insert (array (arg #1)) (elem (arg #0))) (return (arg #1)) (return (fresh (array (elem (arg #0)))))))
("Ljava/util/AbstractCollection;.toString:()Ljava/lang/String;" ((observe (elem (arg #0)))))
; If the argument is the receiver itself, `equals` returns true; that
; identity check tells only the receiver apart. Otherwise it tests whether the
; argument is a list or a set and compares the elements of the two.
("Ljava/util/AbstractList;.equals:(Ljava/lang/Object;)Z" ((instance-of (arg #1) "Ljava/util/List;") (compare (elem (arg #0)) (elem (arg #1)))))
("Ljava/util/AbstractSet;.equals:(Ljava/lang/Object;)Z" ((instance-of (arg #1) "Ljava/util/Set;") (compare (elem (arg #0)) (elem (arg #1)))))

; java.util.List. Adding to a modeled list never compares.
("Ljava/util/List;.add:(Ljava/lang/Object;)Z" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/List;.add:(ILjava/lang/Object;)V" ((insert (elem (arg #0)) (arg #2))))
("Ljava/util/List;.addAll:(Ljava/util/Collection;)Z" ((insert (elem (arg #0)) (elem (arg #1)))))
("Ljava/util/List;.addAll:(ILjava/util/Collection;)Z" ((insert (elem (arg #0)) (elem (arg #2)))))
("Ljava/util/List;.get:(I)Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/List;.indexOf:(Ljava/lang/Object;)I" ((compare (arg #1) (elem (arg #0)))))
("Ljava/util/List;.lastIndexOf:(Ljava/lang/Object;)I" ((compare (arg #1) (elem (arg #0)))))
("Ljava/util/List;.listIterator:()Ljava/util/ListIterator;" ((return (view (arg #0) (elem elem)))))
("Ljava/util/List;.listIterator:(I)Ljava/util/ListIterator;" ((return (view (arg #0) (elem elem)))))
("Ljava/util/List;.remove:(I)Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/List;.set:(ILjava/lang/Object;)Ljava/lang/Object;" ((insert (elem (arg #0)) (arg #2)) (return (elem (arg #0)))))
("Ljava/util/List;.subList:(II)Ljava/util/List;" ((return (view (arg #0) (elem elem)))))

; java.util.Iterator and java.util.ListIterator
("Ljava/util/Iterator;.hasNext:()Z" ((inert (arg #0))))
("Ljava/util/Iterator;.next:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Iterator;.remove:()V" ((inert (arg #0))))
("Ljava/util/ListIterator;.add:(Ljava/lang/Object;)V" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/ListIterator;.hasPrevious:()Z" ((inert (arg #0))))
("Ljava/util/ListIterator;.nextIndex:()I" ((inert (arg #0))))
("Ljava/util/ListIterator;.previous:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/ListIterator;.previousIndex:()I" ((inert (arg #0))))
("Ljava/util/ListIterator;.set:(Ljava/lang/Object;)V" ((insert (elem (arg #0)) (arg #1))))

; java.util.Queue and java.util.Deque. Adding to a modeled queue never
; compares.
("Ljava/util/Queue;.add:(Ljava/lang/Object;)Z" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/Queue;.element:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Queue;.offer:(Ljava/lang/Object;)Z" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/Queue;.peek:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Queue;.poll:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Queue;.remove:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.addFirst:(Ljava/lang/Object;)V" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/Deque;.addLast:(Ljava/lang/Object;)V" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/Deque;.descendingIterator:()Ljava/util/Iterator;" ((return (view (arg #0) (elem elem)))))
("Ljava/util/Deque;.getFirst:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.getLast:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.offerFirst:(Ljava/lang/Object;)Z" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/Deque;.offerLast:(Ljava/lang/Object;)Z" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/Deque;.peekFirst:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.peekLast:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.pollFirst:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.pollLast:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.pop:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.push:(Ljava/lang/Object;)V" ((insert (elem (arg #0)) (arg #1))))
("Ljava/util/Deque;.removeFirst:()Ljava/lang/Object;" ((return (elem (arg #0)))))
("Ljava/util/Deque;.removeLast:()Ljava/lang/Object;" ((return (elem (arg #0)))))

; java.util.Map
("Ljava/util/Map;.clear:()V" ((inert (arg #0))))
("Ljava/util/Map;.containsKey:(Ljava/lang/Object;)Z" ((compare (arg #1) (key (arg #0)))))
("Ljava/util/Map;.containsValue:(Ljava/lang/Object;)Z" ((compare (arg #1) (val (arg #0)))))
; Most maps throw on adding to their entry set, but some, like
; `ConcurrentHashMap`, put the entry's key and value into the map.
("Ljava/util/Map;.entrySet:()Ljava/util/Set;" ((return (view (arg #0) (elem entries (fill key val))))))
("Ljava/util/Map;.get:(Ljava/lang/Object;)Ljava/lang/Object;" ((compare (arg #1) (key (arg #0))) (return (val (arg #0)))))
("Ljava/util/Map;.getOrDefault:(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ((compare (arg #1) (key (arg #0))) (return (val (arg #0))) (return (arg #2))))
("Ljava/util/Map;.hashCode:()I" ((inert (arg #0))))
("Ljava/util/Map;.isEmpty:()Z" ((inert (arg #0))))
("Ljava/util/Map;.keySet:()Ljava/util/Set;" ((return (view (arg #0) (elem key)))))
("Ljava/util/Map;.put:(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ((compare (arg #1) (key (arg #0))) (insert (key (arg #0)) (arg #1)) (insert (val (arg #0)) (arg #2)) (return (val (arg #0)))))
("Ljava/util/Map;.putAll:(Ljava/util/Map;)V" ((compare (key (arg #1)) (key (arg #0))) (insert (key (arg #0)) (key (arg #1))) (insert (val (arg #0)) (val (arg #1)))))
("Ljava/util/Map;.putIfAbsent:(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ((compare (arg #1) (key (arg #0))) (insert (key (arg #0)) (arg #1)) (insert (val (arg #0)) (arg #2)) (return (val (arg #0)))))
("Ljava/util/Map;.remove:(Ljava/lang/Object;)Ljava/lang/Object;" ((compare (arg #1) (key (arg #0))) (return (val (arg #0)))))
("Ljava/util/Map;.remove:(Ljava/lang/Object;Ljava/lang/Object;)Z" ((compare (arg #1) (key (arg #0))) (compare (arg #2) (val (arg #0)))))
("Ljava/util/Map;.size:()I" ((inert (arg #0))))
("Ljava/util/Map;.values:()Ljava/util/Collection;" ((return (view (arg #0) (elem val)))))
("Ljava/util/AbstractMap;.equals:(Ljava/lang/Object;)Z" ((instance-of (arg #1) "Ljava/util/Map;") (compare (key (arg #0)) (key (arg #1))) (compare (val (arg #0)) (val (arg #1)))))
("Ljava/util/Map$Entry;.equals:(Ljava/lang/Object;)Z" ((instance-of (arg #1) "Ljava/util/Map$Entry;") (compare (key (arg #0)) (key (arg #1))) (compare (val (arg #0)) (val (arg #1)))))
("Ljava/util/Map$Entry;.getKey:()Ljava/lang/Object;" ((return (key (arg #0)))))
("Ljava/util/Map$Entry;.getValue:()Ljava/lang/Object;" ((return (val (arg #0)))))
("Ljava/util/Map$Entry;.hashCode:()I" ((inert (arg #0))))
("Ljava/util/Map$Entry;.setValue:(Ljava/lang/Object;)Ljava/lang/Object;" ((insert (val (arg #0)) (arg #1)) (return (val (arg #0)))))
("Ljava/util/AbstractMap;.toString:()Ljava/lang/String;" ((observe (key (arg #0))) (observe (val (arg #0)))))

; Constructors of empty collections and of copies.
("Ljava/util/ArrayList;.<init>:()V" ((inert (arg #0))))
("Ljava/util/ArrayList;.<init>:(I)V" ((inert (arg #0))))
("Ljava/util/ArrayList;.<init>:(Ljava/util/Collection;)V" ((insert (elem (arg #0)) (elem (arg #1)))))
("Ljava/util/LinkedList;.<init>:()V" ((inert (arg #0))))
("Ljava/util/LinkedList;.<init>:(Ljava/util/Collection;)V" ((insert (elem (arg #0)) (elem (arg #1)))))
("Ljava/util/ArrayDeque;.<init>:()V" ((inert (arg #0))))
("Ljava/util/ArrayDeque;.<init>:(I)V" ((inert (arg #0))))
("Ljava/util/ArrayDeque;.<init>:(Ljava/util/Collection;)V" ((insert (elem (arg #0)) (elem (arg #1)))))
("Ljava/util/HashSet;.<init>:()V" ((inert (arg #0))))
("Ljava/util/HashSet;.<init>:(I)V" ((inert (arg #0))))
("Ljava/util/HashSet;.<init>:(IF)V" ((inert (arg #0))))
("Ljava/util/HashSet;.<init>:(Ljava/util/Collection;)V" ((insert (elem (arg #0)) (elem (arg #1))) (compare (elem (arg #1)) (elem (arg #1)))))
("Ljava/util/LinkedHashSet;.<init>:()V" ((inert (arg #0))))
("Ljava/util/LinkedHashSet;.<init>:(I)V" ((inert (arg #0))))
("Ljava/util/LinkedHashSet;.<init>:(IF)V" ((inert (arg #0))))
("Ljava/util/LinkedHashSet;.<init>:(Ljava/util/Collection;)V" ((insert (elem (arg #0)) (elem (arg #1))) (compare (elem (arg #1)) (elem (arg #1)))))
("Ljava/util/HashMap;.<init>:()V" ((inert (arg #0))))
("Ljava/util/HashMap;.<init>:(I)V" ((inert (arg #0))))
("Ljava/util/HashMap;.<init>:(IF)V" ((inert (arg #0))))
("Ljava/util/HashMap;.<init>:(Ljava/util/Map;)V" ((insert (key (arg #0)) (key (arg #1))) (insert (val (arg #0)) (val (arg #1))) (compare (key (arg #1)) (key (arg #1)))))
("Ljava/util/LinkedHashMap;.<init>:()V" ((inert (arg #0))))
("Ljava/util/LinkedHashMap;.<init>:(I)V" ((inert (arg #0))))
("Ljava/util/LinkedHashMap;.<init>:(IF)V" ((inert (arg #0))))
("Ljava/util/LinkedHashMap;.<init>:(IFZ)V" ((inert (arg #0))))
("Ljava/util/LinkedHashMap;.<init>:(Ljava/util/Map;)V" ((insert (key (arg #0)) (key (arg #1))) (insert (val (arg #0)) (val (arg #1))) (compare (key (arg #1)) (key (arg #1)))))
("Ljava/util/concurrent/ConcurrentHashMap;.<init>:()V" ((inert (arg #0))))
("Ljava/util/concurrent/ConcurrentHashMap;.<init>:(I)V" ((inert (arg #0))))
("Ljava/util/concurrent/ConcurrentHashMap;.<init>:(Ljava/util/Map;)V" ((insert (key (arg #0)) (key (arg #1))) (insert (val (arg #0)) (val (arg #1))) (compare (key (arg #1)) (key (arg #1)))))

; Factories and views.
("Ljava/util/Arrays;.asList:([Ljava/lang/Object;)Ljava/util/List;" ((return (view (arg #0) (elem array)))))
("Ljava/util/Collections;.emptyList:()Ljava/util/List;" ((return (fresh))))
("Ljava/util/Collections;.emptyMap:()Ljava/util/Map;" ((return (fresh))))
("Ljava/util/Collections;.emptySet:()Ljava/util/Set;" ((return (fresh))))
; Adding to the set puts the element into the map with the value `Boolean.TRUE`.
("Ljava/util/Collections;.newSetFromMap:(Ljava/util/Map;)Ljava/util/Set;" ((return (view (arg #0) (elem key (fill val))))))
("Ljava/util/Collections;.singleton:(Ljava/lang/Object;)Ljava/util/Set;" ((return (fresh (elem (arg #0))))))
("Ljava/util/Collections;.singletonList:(Ljava/lang/Object;)Ljava/util/List;" ((return (fresh (elem (arg #0))))))
("Ljava/util/Collections;.singletonMap:(Ljava/lang/Object;Ljava/lang/Object;)Ljava/util/Map;" ((return (fresh (key (arg #0)) (val (arg #1))))))
("Ljava/util/Collections;.synchronizedList:(Ljava/util/List;)Ljava/util/List;" ((return (view (arg #0) (elem elem)))))
("Ljava/util/Collections;.synchronizedMap:(Ljava/util/Map;)Ljava/util/Map;" ((return (view (arg #0) (key key) (val val)))))
("Ljava/util/Collections;.synchronizedSet:(Ljava/util/Set;)Ljava/util/Set;" ((return (view (arg #0) (elem elem)))))
("Ljava/util/Collections;.unmodifiableCollection:(Ljava/util/Collection;)Ljava/util/Collection;" ((return (view (arg #0) (elem elem)))))
("Ljava/util/Collections;.unmodifiableList:(Ljava/util/List;)Ljava/util/List;" ((return (view (arg #0) (elem elem)))))
("Ljava/util/Collections;.unmodifiableMap:(Ljava/util/Map;)Ljava/util/Map;" ((return (view (arg #0) (key key) (val val)))))
("Ljava/util/Collections;.unmodifiableSet:(Ljava/util/Set;)Ljava/util/Set;" ((return (view (arg #0) (elem elem)))))

; java.util.Objects
("Ljava/util/Objects;.equals:(Ljava/lang/Object;Ljava/lang/Object;)Z" ((compare (arg #0) (arg #1))))
("Ljava/util/Objects;.hash:([Ljava/lang/Object;)I" ((inert (array (arg #0)))))
("Ljava/util/Objects;.hashCode:(Ljava/lang/Object;)I" ((inert (arg #0))))
("Ljava/util/Objects;.isNull:(Ljava/lang/Object;)Z" ((inert (arg #0))))
("Ljava/util/Objects;.nonNull:(Ljava/lang/Object;)Z" ((inert (arg #0))))
("Ljava/util/Objects;.requireNonNull:(Ljava/lang/Object;)Ljava/lang/Object;" ((return (arg #0))))
("Ljava/util/Objects;.requireNonNull:(Ljava/lang/Object;Ljava/lang/String;)Ljava/lang/Object;" ((return (arg #0)) (inert (arg #1))))
)SUMMARIES";
}

} // namespace library_summaries
