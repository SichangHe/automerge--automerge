// The queue of changes that wait for their dependencies (staging.rs), copied and proved.
//
// `prepare` returns the queued changes that can be applied now, in an order in which every change comes after its
// dependencies, and leaves out only changes with a dependency that is neither applied nor in the result.
use vstd::prelude::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::ControlFlow;
use crate::hash::*;
use crate::conform::*;
use crate::graph::{ChangeGraph, cg_doc, g_inv};

verus! {
broadcast use {vstd::std_specs::hash::group_hash_axioms, group_hash, axiom_hash_key, lemma_obeys_eq, group_wf};

// CHANGE [Q1]: `incoming_actor_seqs` is dropped, here and in ChangeBatch. The real code only reads it in a debug
// assertion and in ChangeBatch::push; `seq_taken` scans the changes instead.
pub struct StagedChanges {
    pub changes: Vec<Change>,
    /// Hash membership for staged changes.
    pub hashes: HashSet<ChangeHash>,
}
pub open spec fn has_hash(v: Seq<Change>, h: ChangeHash) -> bool { exists|i: int| 0 <= i < v.len() && chash(#[trigger] v[i]) == h }
pub open spec fn distinct(v: Seq<Change>) -> bool { forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && chash(#[trigger] v[i]) == chash(#[trigger] v[j]) ==> i == j }
// same actor and same number
pub open spec fn same_seq(a: ChangeHash, b: ChangeHash) -> bool { hactor(a) == hactor(b) && hseq(a) == hseq(b) }
// no two of the changes have the same actor and number
pub open spec fn seqs_distinct(v: Seq<Change>) -> bool { forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && same_seq(chash(#[trigger] v[i]), chash(#[trigger] v[j])) ==> i == j }
// no change has the actor and number of an applied change
pub open spec fn seqs_new(v: Seq<Change>, hs: Seq<ChangeHash>) -> bool { forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < hs.len() ==> !same_seq(chash(#[trigger] v[i]), #[trigger] hs[j]) }
// valid changes, each once, no actor number twice, and `hashes` holds their hashes
pub open spec fn set_ok(v: Seq<Change>, hashes: Set<ChangeHash>) -> bool {
    chgs_ok(v) && distinct(v) && seqs_distinct(v) && forall|h: ChangeHash| #[trigger] hashes.contains(h) <==> has_hash(v, h)
}
pub open spec fn staged_ok(s: StagedChanges) -> bool { set_ok(s.changes@, s.hashes@) }
pub proof fn lemma_chgs_has(v: Seq<Change>, h: ChangeHash) ensures chgs_set(v).contains(rank(h)) <==> has_hash(v, h), {
    if chgs_set(v).contains(rank(h)) { let i = choose|i: int| 0 <= i < v.len() && rank(chash(#[trigger] v[i])) == rank(h); assert(chash(v[i]) == h); }
    if has_hash(v, h) { let i = choose|i: int| 0 <= i < v.len() && chash(#[trigger] v[i]) == h; assert(rank(chash(v[i])) == rank(h)); }
}
pub proof fn lemma_hash_push(v: Seq<Change>, c: Change, h: ChangeHash) ensures has_hash(v.push(c), h) <==> has_hash(v, h) || h == chash(c), {
    let w = v.push(c);
    if has_hash(v, h) { let i = choose|i: int| 0 <= i < v.len() && chash(#[trigger] v[i]) == h; assert(w[i] == v[i]); }
    assert(w[v.len() as int] == c);
    if has_hash(w, h) { let i = choose|i: int| 0 <= i < w.len() && chash(#[trigger] w[i]) == h; if i < v.len() { assert(v[i] == w[i]); } }
}

// =====================================================================================
// Counting
// =====================================================================================
// how many entries of `d` are in the set
pub open spec fn cnt(d: Seq<ChangeHash>, b: ISet<ChangeHash>) -> nat decreases d.len() {
    if d.len() == 0 { 0 } else { cnt(d.drop_last(), b) + if b.contains(d.last()) { 1nat } else { 0nat } }
}
pub open spec fn just(h: ChangeHash) -> ISet<ChangeHash> { ISet::empty().insert(h) }
// how often `i` occurs in `v`
pub open spec fn occ(v: Seq<usize>, i: int) -> nat decreases v.len() {
    if v.len() == 0 { 0 } else { occ(v.drop_last(), i) + if v.last() == i { 1nat } else { 0nat } }
}
proof fn lemma_cnt_bound(d: Seq<ChangeHash>, b: ISet<ChangeHash>) ensures cnt(d, b) <= d.len(), decreases d.len(), { if d.len() > 0 { lemma_cnt_bound(d.drop_last(), b); } }
proof fn lemma_cnt_zero(d: Seq<ChangeHash>, b: ISet<ChangeHash>) ensures cnt(d, b) == 0 <==> forall|h: ChangeHash| #[trigger] d.contains(h) ==> !b.contains(h), decreases d.len(), {
    if d.len() > 0 {
        let e = d.drop_last(); lemma_cnt_zero(e, b);
        assert(d.contains(d.last()));
        assert forall|h: ChangeHash| e.contains(h) implies #[trigger] d.contains(h) by { let i = choose|i: int| 0 <= i < e.len() && e[i] == h; assert(d[i] == h); }
        assert forall|h: ChangeHash| #[trigger] d.contains(h) implies e.contains(h) || h == d.last() by { let i = choose|i: int| 0 <= i < d.len() && d[i] == h; if i < e.len() { assert(e[i] == h); } }
        if cnt(d, b) == 0 { assert forall|h: ChangeHash| #[trigger] d.contains(h) implies !b.contains(h) by { assert(e.contains(h) || h == d.last()); } }
        else if cnt(e, b) != 0 { let h = choose|h: ChangeHash| #[trigger] e.contains(h) && b.contains(h); assert(d.contains(h)); }
    } else { assert forall|h: ChangeHash| #[trigger] d.contains(h) implies !b.contains(h) by { } }
}
proof fn lemma_cnt_split(d: Seq<ChangeHash>, b: ISet<ChangeHash>, h: ChangeHash) requires b.contains(h), ensures cnt(d, b) == cnt(d, b.remove(h)) + cnt(d, just(h)), decreases d.len(), {
    if d.len() > 0 { lemma_cnt_split(d.drop_last(), b, h); }
}
proof fn lemma_cnt_push(d: Seq<ChangeHash>, k: int, b: ISet<ChangeHash>) requires 0 <= k < d.len(), ensures cnt(d.take(k + 1), b) == cnt(d.take(k), b) + if b.contains(d[k]) { 1nat } else { 0nat }, {
    assert(d.take(k + 1).drop_last() =~= d.take(k));
}
proof fn lemma_occ_push(v: Seq<usize>, x: usize, i: int) ensures occ(v.push(x), i) == occ(v, i) + if x == i { 1nat } else { 0nat }, { assert(v.push(x).drop_last() =~= v); }
proof fn lemma_occ_skip(v: Seq<usize>, p: int, i: int) requires 0 <= p < v.len(), ensures occ(v.skip(p), i) == occ(v.skip(p + 1), i) + if v[p] == i { 1nat } else { 0nat }, decreases v.len() - p, {
    let a = v.skip(p); let b = v.skip(p + 1);
    assert(a.last() == v.last());
    if p + 1 == v.len() { assert(a.drop_last().len() == 0); assert(occ(a.drop_last(), i) == 0); assert(b.len() == 0); assert(occ(b, i) == 0); } else {
        assert(b.last() == v.last());
        let w = v.drop_last();
        lemma_occ_skip(w, p, i);
        assert(a.drop_last() =~= w.skip(p)); assert(b.drop_last() =~= w.skip(p + 1));
    }
}
proof fn lemma_occ_zero(v: Seq<usize>, i: int) requires forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] != i, ensures occ(v, i) == 0, decreases v.len(), {
    if v.len() > 0 { assert(v[v.len() - 1] != i); assert forall|k: int| 0 <= k < v.drop_last().len() implies #[trigger] v.drop_last()[k] != i by { assert(v[k] != i); } lemma_occ_zero(v.drop_last(), i); }
}

// =====================================================================================
// Preparation
// =====================================================================================
// dependencies of queued change i
pub open spec fn cdeps(cs: Seq<Change>, i: int) -> Seq<ChangeHash> { hdeps(chash(cs[i])) }
// the hashes of the first changes in the order
pub open spec fn emitted(cs: Seq<Change>, o: Seq<usize>) -> ISet<ChangeHash> { ISet::new(|h: ChangeHash| exists|p: int| 0 <= p < o.len() && #[trigger] o[p] < cs.len() && chash(cs[o[p] as int]) == h) }
// hashes that still block their dependents: neither applied nor emitted
pub open spec fn blocking(cs: Seq<Change>, doc: ISet<int>, o: Seq<usize>) -> ISet<ChangeHash> { ISet::new(|h: ChangeHash| !doc.contains(rank(h)) && !emitted(cs, o).contains(h)) }
pub open spec fn waiters(m: Map<ChangeHash, Vec<usize>>, h: ChangeHash) -> Seq<usize> { if m.contains_key(h) { m[h]@ } else { Seq::empty() } }
// every position of the order holds a change whose dependencies are applied or come earlier; no change twice
pub open spec fn ordered_ok(cs: Seq<Change>, doc: ISet<int>, o: Seq<usize>) -> bool {
    &&& forall|p: int| 0 <= p < o.len() ==> #[trigger] o[p] < cs.len()
    &&& forall|p: int, q: int| 0 <= p < o.len() && 0 <= q < o.len() && #[trigger] o[p] == #[trigger] o[q] ==> p == q
    &&& forall|p: int, h: ChangeHash| 0 <= p < o.len() && #[trigger] cdeps(cs, o[p] as int).contains(h) ==> doc.contains(rank(h)) || #[trigger] emitted(cs, o.take(p)).contains(h)
}
// a change left out of the order has a dependency that is neither applied nor in the order
pub open spec fn maximal(cs: Seq<Change>, doc: ISet<int>, o: Seq<usize>) -> bool {
    forall|i: int| 0 <= i < cs.len() && !(#[trigger] o.contains(i as usize)) ==> exists|h: ChangeHash| #[trigger] cdeps(cs, i).contains(h) && blocking(cs, doc, o).contains(h)
}
// entries of `ready` and `ordered`: each index once, exactly those with waiting count 0
pub open spec fn seen_ok(n: nat, w: Seq<usize>, seen: Seq<usize>) -> bool {
    &&& forall|p: int| 0 <= p < seen.len() ==> #[trigger] seen[p] < n && w[seen[p] as int] == 0
    &&& forall|p: int, q: int| 0 <= p < seen.len() && 0 <= q < seen.len() && #[trigger] seen[p] == #[trigger] seen[q] ==> p == q
    &&& forall|i: int| 0 <= i < n && #[trigger] w[i] == 0 ==> seen.contains(i as usize)
}
// `waiting[i]` counts change i's blocking dependencies; the lists hold each waiting change once per such dependency
#[verifier::opaque]
pub open spec fn pr_inv(cs: Seq<Change>, doc: ISet<int>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>, ready: Seq<usize>, o: Seq<usize>) -> bool {
    let b = blocking(cs, doc, o);
    &&& w.len() == cs.len()
    &&& forall|i: int| 0 <= i < cs.len() ==> #[trigger] w[i] == cnt(cdeps(cs, i), b)
    &&& forall|h: ChangeHash, i: int| b.contains(h) && 0 <= i < cs.len() ==> #[trigger] occ(waiters(m, h), i) == cnt(cdeps(cs, i), just(h))
    &&& forall|h: ChangeHash, k: int| 0 <= k < waiters(m, h).len() ==> #[trigger] waiters(m, h)[k] < cs.len()
    &&& seen_ok(cs.len(), w, o + ready)
    &&& ordered_ok(cs, doc, o)
}
// while the dependents `l` of the change just emitted are being visited, from position p on
#[verifier::opaque]
pub open spec fn vis_inv(cs: Seq<Change>, b: ISet<ChangeHash>, w: Seq<usize>, l: Seq<usize>, p: int, seen: Seq<usize>) -> bool {
    &&& w.len() == cs.len()
    &&& forall|i: int| 0 <= i < cs.len() ==> #[trigger] w[i] == cnt(cdeps(cs, i), b) + occ(l.skip(p), i)
    &&& seen_ok(cs.len(), w, seen)
}
proof fn lemma_vis_start(cs: Seq<Change>, doc: ISet<int>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>, rest: Seq<usize>, o: Seq<usize>, x: usize)
    requires pr_inv(cs, doc, w, m, seq![x] + rest, o), distinct(cs), forall|i: int| 0 <= i < cs.len() ==> !doc.contains(rank(chash(#[trigger] cs[i]))),
    ensures x < cs.len(), vis_inv(cs, blocking(cs, doc, o.push(x)), w, waiters(m, chash(cs[x as int])), 0, o.push(x) + rest),
        ordered_ok(cs, doc, o.push(x)), blocking(cs, doc, o.push(x)) == blocking(cs, doc, o).remove(chash(cs[x as int])), blocking(cs, doc, o).contains(chash(cs[x as int])),
        o.len() < cs.len(),
{
    reveal(pr_inv); reveal(vis_inv);
    let o2 = o.push(x); let b = blocking(cs, doc, o); let b2 = blocking(cs, doc, o2); let s = o + (seq![x] + rest);
    assert(s[o.len() as int] == x); assert(x < cs.len());
    let hx = chash(cs[x as int]);
    assert(o2 + rest =~= s);
    assert(!emitted(cs, o).contains(hx)) by {
        if emitted(cs, o).contains(hx) { let p = choose|p: int| 0 <= p < o.len() && #[trigger] o[p] < cs.len() && chash(cs[o[p] as int]) == hx; assert(o[p] == x); assert(s[p] == s[o.len() as int]); }
    }
    assert forall|h: ChangeHash| emitted(cs, o2).contains(h) <==> emitted(cs, o).contains(h) || h == hx by {
        if emitted(cs, o).contains(h) { let p = choose|p: int| 0 <= p < o.len() && #[trigger] o[p] < cs.len() && chash(cs[o[p] as int]) == h; assert(o2[p] == o[p]); }
        assert(o2[o.len() as int] == x);
        if emitted(cs, o2).contains(h) { let p = choose|p: int| 0 <= p < o2.len() && #[trigger] o2[p] < cs.len() && chash(cs[o2[p] as int]) == h; if p < o.len() { assert(o[p] == o2[p]); } }
    }
    assert(!doc.contains(rank(hx))) by { assert(chash(cs[x as int]) == hx); }
    assert(b2 =~= b.remove(hx));
    let l = waiters(m, hx);
    assert(l.skip(0) =~= l);
    assert forall|i: int| 0 <= i < cs.len() implies #[trigger] w[i] == cnt(cdeps(cs, i), b2) + occ(l.skip(0), i) by { lemma_cnt_split(cdeps(cs, i), b, hx); assert(occ(waiters(m, hx), i) == cnt(cdeps(cs, i), just(hx))); }
    assert(ordered_ok(cs, doc, o2)) by {
        assert forall|p: int| 0 <= p < o2.len() implies #[trigger] o2[p] < cs.len() by { if p < o.len() { assert(o[p] < cs.len()); } }
        assert forall|p: int, q: int| 0 <= p < o2.len() && 0 <= q < o2.len() && #[trigger] o2[p] == #[trigger] o2[q] implies p == q by { assert(s[p] == o2[p] && s[q] == o2[q]); }
        assert forall|p: int, h: ChangeHash| 0 <= p < o2.len() && #[trigger] cdeps(cs, o2[p] as int).contains(h) implies doc.contains(rank(h)) || #[trigger] emitted(cs, o2.take(p)).contains(h) by {
            if p < o.len() { assert(o2.take(p) =~= o.take(p)); assert(o2[p] == o[p]); assert(cdeps(cs, o[p] as int).contains(h)); }
            else {
                assert(o2.take(p) =~= o); assert(w[s[o.len() as int] as int] == 0); lemma_cnt_zero(cdeps(cs, x as int), b);
                assert(!b.contains(h));
            }
        }
    }
    lemma_order_len(cs, doc, o2);
}
// an order has at most one entry per change
pub proof fn lemma_order_len(cs: Seq<Change>, doc: ISet<int>, o: Seq<usize>) requires ordered_ok(cs, doc, o), ensures o.len() <= cs.len(), {
    let f = o.map_values(|x: usize| x as int);
    assert(f.no_duplicates()) by { assert forall|p: int, q: int| 0 <= p < f.len() && 0 <= q < f.len() && p != q implies f[p] != f[q] by { assert(o[p] as int == f[p] && o[q] as int == f[q]); } }
    f.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, cs.len() as int);
    assert(f.to_set().subset_of(vstd::set_lib::set_int_range(0, cs.len() as int))) by {
        assert forall|y: int| f.to_set().contains(y) implies vstd::set_lib::set_int_range(0, cs.len() as int).contains(y) by { let p = choose|p: int| 0 <= p < f.len() && f[p] == y; assert(o[p] < cs.len()); }
    }
    vstd::set_lib::lemma_len_subset(f.to_set(), vstd::set_lib::set_int_range(0, cs.len() as int));
}
// one step of the visit: the dependent at position p waits for one dependency less
proof fn lemma_vis_step(cs: Seq<Change>, b: ISet<ChangeHash>, w: Seq<usize>, l: Seq<usize>, p: int, seen: Seq<usize>, w2: Seq<usize>, seen2: Seq<usize>)
    requires vis_inv(cs, b, w, l, p, seen), 0 <= p < l.len(), l[p] < cs.len(), w[l[p] as int] > 0 ==> w2 == w.update(l[p] as int, (w[l[p] as int] - 1) as usize) && seen2 == (if w2[l[p] as int] == 0 { seen.push(l[p]) } else { seen }),
    ensures w[l[p] as int] > 0, vis_inv(cs, b, w2, l, p + 1, seen2),
{
    reveal(vis_inv);
    let x = l[p] as int;
    lemma_occ_skip(l, p, x); assert(w[x] > 0);
    assert forall|i: int| 0 <= i < cs.len() implies #[trigger] w2[i] == cnt(cdeps(cs, i), b) + occ(l.skip(p + 1), i) by { lemma_occ_skip(l, p, i); assert(w[i] == cnt(cdeps(cs, i), b) + occ(l.skip(p), i)); }
    assert(seen_ok(cs.len(), w2, seen2)) by {
        assert forall|q: int| 0 <= q < seen2.len() implies #[trigger] seen2[q] < cs.len() && w2[seen2[q] as int] == 0 by { if q < seen.len() { assert(seen[q] < cs.len() && w[seen[q] as int] == 0); } }
        assert forall|q: int, r: int| 0 <= q < seen2.len() && 0 <= r < seen2.len() && #[trigger] seen2[q] == #[trigger] seen2[r] implies q == r by {
            if q < seen.len() { assert(seen2[q] == seen[q] && w[seen[q] as int] == 0); }
            if r < seen.len() { assert(seen2[r] == seen[r] && w[seen[r] as int] == 0); }
        }
        assert forall|i: int| 0 <= i < cs.len() && #[trigger] w2[i] == 0 implies seen2.contains(i as usize) by {
            if i == x { assert(seen2[seen.len() as int] == i); } else { assert(w[i] == 0); let q = choose|q: int| 0 <= q < seen.len() && seen[q] == i as usize; assert(seen2[q] == i as usize); }
        }
    }
}
proof fn lemma_vis_end(cs: Seq<Change>, doc: ISet<int>, w0: Seq<usize>, m0: Map<ChangeHash, Vec<usize>>, r0: Seq<usize>, o0: Seq<usize>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>, ready: Seq<usize>, o: Seq<usize>, l: Seq<usize>, hx: ChangeHash)
    requires pr_inv(cs, doc, w0, m0, r0, o0), m == m0.remove(hx), blocking(cs, doc, o) == blocking(cs, doc, o0).remove(hx), ordered_ok(cs, doc, o),
        vis_inv(cs, blocking(cs, doc, o), w, l, l.len() as int, o + ready),
    ensures pr_inv(cs, doc, w, m, ready, o),
{
    reveal(pr_inv); reveal(vis_inv);
    assert forall|i: int| 0 <= i < cs.len() implies #[trigger] w[i] == cnt(cdeps(cs, i), blocking(cs, doc, o)) by { assert(l.skip(l.len() as int).len() == 0); }
    assert forall|h: ChangeHash, i: int| blocking(cs, doc, o).contains(h) && 0 <= i < cs.len() implies #[trigger] occ(waiters(m, h), i) == cnt(cdeps(cs, i), just(h)) by { assert(waiters(m, h) == waiters(m0, h)); }
    assert forall|h: ChangeHash, k: int| 0 <= k < waiters(m, h).len() implies #[trigger] waiters(m, h)[k] < cs.len() by { assert(waiters(m, h) == waiters(m0, h)); }
}
proof fn lemma_pr_done(cs: Seq<Change>, doc: ISet<int>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>, o: Seq<usize>)
    requires pr_inv(cs, doc, w, m, Seq::empty(), o), cs.len() <= usize::MAX, ensures ordered_ok(cs, doc, o), maximal(cs, doc, o),
{
    reveal(pr_inv);
    assert(o + Seq::<usize>::empty() =~= o);
    assert forall|i: int| 0 <= i < cs.len() && !(#[trigger] o.contains(i as usize)) implies exists|h: ChangeHash| #[trigger] cdeps(cs, i).contains(h) && blocking(cs, doc, o).contains(h) by {
        assert(w[i] != 0); lemma_cnt_zero(cdeps(cs, i), blocking(cs, doc, o));
    }
}
// while the tables are built: changes before `i` are done, of change `i` the first `k` dependencies
#[verifier::opaque]
pub open spec fn bld_inv(cs: Seq<Change>, doc: ISet<int>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>, i: int, k: int) -> bool {
    let b = blocking(cs, doc, Seq::empty());
    &&& w.len() == cs.len()
    &&& forall|j: int| 0 <= j < i ==> #[trigger] w[j] == cnt(cdeps(cs, j), b)
    &&& i < cs.len() ==> w[i] == cnt(cdeps(cs, i).take(k), b)
    &&& forall|j: int| i < j < cs.len() ==> #[trigger] w[j] == 0
    &&& forall|h: ChangeHash, j: int| b.contains(h) && 0 <= j < i ==> #[trigger] occ(waiters(m, h), j) == cnt(cdeps(cs, j), just(h))
    &&& forall|h: ChangeHash| b.contains(h) && i < cs.len() ==> #[trigger] occ(waiters(m, h), i) == cnt(cdeps(cs, i).take(k), just(h))
    &&& forall|h: ChangeHash, q: int| 0 <= q < waiters(m, h).len() ==> #[trigger] waiters(m, h)[q] <= i && waiters(m, h)[q] < cs.len()
}
proof fn lemma_bld_start(cs: Seq<Change>, doc: ISet<int>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>)
    requires w.len() == cs.len(), forall|j: int| 0 <= j < cs.len() ==> #[trigger] w[j] == 0, m == Map::<ChangeHash, Vec<usize>>::empty(), ensures bld_inv(cs, doc, w, m, 0, 0),
{ reveal(bld_inv); }
proof fn lemma_bld_dep(cs: Seq<Change>, doc: ISet<int>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>, i: usize, k: int, w2: Seq<usize>, m2: Map<ChangeHash, Vec<usize>>)
    requires bld_inv(cs, doc, w, m, i as int, k), i < cs.len(), 0 <= k < cdeps(cs, i as int).len(),
        ({ let h = cdeps(cs, i as int)[k];
           if doc.contains(rank(h)) { w2 == w && m2 == m } else { w[i as int] < usize::MAX ==> w2 == w.update(i as int, (w[i as int] + 1) as usize) && m2.contains_key(h) && m2[h]@ == waiters(m, h).push(i) && m2.remove(h) == m.remove(h) } }),
    ensures w[i as int] <= k, w[i as int] < usize::MAX ==> bld_inv(cs, doc, w2, m2, i as int, k + 1),
{
    reveal(bld_inv);
    let d = cdeps(cs, i as int); let h = d[k]; let b = blocking(cs, doc, Seq::empty());
    lemma_cnt_bound(d.take(k), b); lemma_cnt_push(d, k, b);
    if w[i as int] < usize::MAX {
        assert(b.contains(h) == !doc.contains(rank(h)));
        assert forall|x: ChangeHash| x != h && !doc.contains(rank(h)) implies #[trigger] waiters(m2, x) == waiters(m, x) by { assert(m2.remove(h).contains_key(x) == m.remove(h).contains_key(x)); if m.contains_key(x) { assert(m2.remove(h)[x] == m.remove(h)[x]); } }
        assert forall|x: ChangeHash, j: int| b.contains(x) && 0 <= j < i implies #[trigger] occ(waiters(m2, x), j) == cnt(cdeps(cs, j), just(x)) by {
            assert(occ(waiters(m, x), j) == cnt(cdeps(cs, j), just(x))); if x == h { lemma_occ_push(waiters(m, h), i, j); }
        }
        assert forall|x: ChangeHash| b.contains(x) implies #[trigger] occ(waiters(m2, x), i as int) == cnt(d.take(k + 1), just(x)) by {
            assert(occ(waiters(m, x), i as int) == cnt(d.take(k), just(x))); lemma_cnt_push(d, k, just(x)); if x == h { lemma_occ_push(waiters(m, h), i, i as int); }
        }
        assert forall|x: ChangeHash, q: int| 0 <= q < waiters(m2, x).len() implies #[trigger] waiters(m2, x)[q] <= i && waiters(m2, x)[q] < cs.len() by {
            if x == h && !doc.contains(rank(h)) { if q < waiters(m, h).len() { assert(waiters(m2, h)[q] == waiters(m, h)[q]); } } else { assert(waiters(m2, x) == waiters(m, x)); }
        }
    }
}
proof fn lemma_bld_next(cs: Seq<Change>, doc: ISet<int>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>, i: int)
    requires bld_inv(cs, doc, w, m, i, cdeps(cs, i).len() as int), 0 <= i < cs.len(), ensures bld_inv(cs, doc, w, m, i + 1, 0),
{
    reveal(bld_inv);
    let d = cdeps(cs, i); assert(d.take(d.len() as int) =~= d);
    assert forall|h: ChangeHash, j: int| blocking(cs, doc, Seq::empty()).contains(h) && 0 <= j < i + 1 implies #[trigger] occ(waiters(m, h), j) == cnt(cdeps(cs, j), just(h)) by { if j == i { assert(occ(waiters(m, h), i) == cnt(d.take(d.len() as int), just(h))); } }
    assert forall|h: ChangeHash| blocking(cs, doc, Seq::empty()).contains(h) && i + 1 < cs.len() implies #[trigger] occ(waiters(m, h), i + 1) == cnt(cdeps(cs, i + 1).take(0), just(h)) by {
        assert forall|q: int| 0 <= q < waiters(m, h).len() implies #[trigger] waiters(m, h)[q] != i + 1 by { assert(waiters(m, h)[q] <= i); }
        lemma_occ_zero(waiters(m, h), i + 1);
    }
}
proof fn lemma_bld_done(cs: Seq<Change>, doc: ISet<int>, w: Seq<usize>, m: Map<ChangeHash, Vec<usize>>, ready: Seq<usize>)
    requires bld_inv(cs, doc, w, m, cs.len() as int, 0), seen_ok(cs.len(), w, ready), ensures pr_inv(cs, doc, w, m, ready, Seq::empty()),
{ reveal(bld_inv); reveal(pr_inv); assert(Seq::<usize>::empty() + ready =~= ready); }

// CHANGE [Q4]: replaces `dependents.entry(dep).or_default().push(index)`.
fn push_dependent(dependents: &mut HashMap<ChangeHash, Vec<usize>>, dep: ChangeHash, index: usize)
    ensures final(dependents)@.contains_key(dep), final(dependents)@[dep]@ == waiters(old(dependents)@, dep).push(index), final(dependents)@.remove(dep) == old(dependents)@.remove(dep),
{
    let ghost m0 = dependents@;
    let mut list = match dependents.remove(&dep) { Some(v) => v, None => Vec::new() };
    list.push(index);
    dependents.insert(dep, list);
    proof { assert(dependents@.remove(dep) =~= m0.remove(dep)); }
}

// CHANGE [Q2]: PreparedChanges and Preparation hold positions in `staged.changes` instead of references to the changes,
// so `Preparation` keeps the staged changes themselves (`changes: &Vec<Change>`).
pub(crate) struct PreparedChanges { pub ordered: Vec<usize> }
impl PreparedChanges {
    pub(crate) fn changes(&self) -> (r: &[usize])
        ensures r@ == self.ordered@,
    {
        self.ordered.as_slice()
    }
}
pub(crate) struct Preparation<'staged> {
    pub changes: &'staged Vec<Change>,
    /// Dependencies not already applied or emitted, including missing history.
    pub waiting: Vec<usize>,
    /// When this hash is emitted, which changes move closer to readiness?
    pub dependents: HashMap<ChangeHash, Vec<usize>>,
    /// Indices into `changes` whose waiting count is zero.
    pub ready: VecDeque<usize>,
    /// References appended in application order.
    pub ordered: Vec<usize>,
}
pub(crate) open spec fn pre_ok(p: Preparation, doc: ISet<int>) -> bool {
    &&& pr_inv(p.changes@, doc, p.waiting@, p.dependents@, p.ready@, p.ordered@) && chgs_ok(p.changes@) && distinct(p.changes@)
    &&& forall|i: int| 0 <= i < p.changes@.len() ==> !doc.contains(rank(chash(#[trigger] p.changes@[i])))
}

impl<'staged> Preparation<'staged> {
    fn new(staged: &'staged StagedChanges, applied: &ChangeGraph) -> (r: Self)
        requires staged_ok(*staged), g_inv(*applied), forall|i: int| 0 <= i < staged.changes@.len() ==> !cg_doc(*applied).contains(rank(chash(#[trigger] staged.changes@[i]))),
        ensures pre_ok(r, cg_doc(*applied)), r.changes@ == staged.changes@, r.ordered@.len() == 0,
    {
        let changes = &staged.changes;
        let ghost cs = changes@; let ghost doc = cg_doc(*applied);

        // CHANGE [Q5]: `vec![0; n]` -> loop; the capacity hints are dropped where Verus has no spec.
        let mut waiting: Vec<usize> = Vec::new();
        while waiting.len() < changes.len()
            invariant waiting@.len() <= cs.len(), cs == changes@, forall|j: int| 0 <= j < waiting@.len() ==> #[trigger] waiting@[j] == 0,
            decreases cs.len() - waiting@.len()
        { waiting.push(0); }
        let mut dependents: HashMap<ChangeHash, Vec<usize>> = HashMap::new();
        let mut ready: VecDeque<usize> = VecDeque::with_capacity(changes.len());
        proof { lemma_bld_start(cs, doc, waiting@, dependents@); }
        // CHANGE [Q3]: iterator `for` loops -> while loops, here and below.
        let mut index: usize = 0;
        while index < changes.len()
            invariant 0 <= index <= cs.len(), cs == changes@, cs == staged.changes@, chgs_ok(cs), g_inv(*applied), doc == cg_doc(*applied), bld_inv(cs, doc, waiting@, dependents@, index as int, 0), waiting@.len() == cs.len(),
                forall|p: int| 0 <= p < ready@.len() ==> #[trigger] ready@[p] < index && waiting@[ready@[p] as int] == 0,
                forall|p: int, q: int| 0 <= p < ready@.len() && 0 <= q < ready@.len() && #[trigger] ready@[p] == #[trigger] ready@[q] ==> p == q,
                forall|i: int| 0 <= i < index && #[trigger] waiting@[i] == 0 ==> ready@.contains(i as usize),
            decreases cs.len() - index
        {
            let change = &changes[index];
            let deps = change.deps();
            assert(change_ok(cs[index as int]));
            let ghost w0 = waiting@;
            let mut k: usize = 0;
            while k < deps.len()
                invariant 0 <= k <= deps@.len(), deps@ == cdeps(cs, index as int), index < cs.len(), g_inv(*applied), doc == cg_doc(*applied), bld_inv(cs, doc, waiting@, dependents@, index as int, k as int), waiting@.len() == cs.len(),
                    forall|j: int| 0 <= j < index ==> #[trigger] waiting@[j] == w0[j],
                decreases deps@.len() - k
            {
                let dep = &deps[k];
                let ghost w1 = waiting@; let ghost m1 = dependents@;
                proof { reveal(bld_inv); lemma_cnt_bound(deps@.take(k as int), blocking(cs, doc, Seq::empty())); }
                if !applied.has_change(dep) {
                    // Missing hashes never emit a notification, so their
                    // dependents remain blocked when the ready queue empties.
                    // CHANGE [Q8]: `v[i] += 1` -> read and `set`. CHANGE [Q4].
                    let n = waiting[index]; waiting.set(index, n + 1);
                    push_dependent(&mut dependents, *dep, index);
                }
                proof { lemma_bld_dep(cs, doc, w1, m1, index, k as int, waiting@, dependents@); }
                k += 1;
            }
            let ghost r0 = ready@;
            if waiting[index] == 0 {
                ready.push_back(index);
            }
            proof {
                lemma_bld_next(cs, doc, waiting@, dependents@, index as int);
                assert forall|p: int| 0 <= p < ready@.len() implies #[trigger] ready@[p] < index + 1 && waiting@[ready@[p] as int] == 0 by { if p < r0.len() { assert(r0[p] == ready@[p]); assert(waiting@[r0[p] as int] == w0[r0[p] as int]); } }
                assert forall|p: int, q: int| 0 <= p < ready@.len() && 0 <= q < ready@.len() && #[trigger] ready@[p] == #[trigger] ready@[q] implies p == q by { if p < r0.len() { assert(r0[p] == ready@[p]); } if q < r0.len() { assert(r0[q] == ready@[q]); } }
                assert forall|i: int| 0 <= i < index + 1 && #[trigger] waiting@[i] == 0 implies ready@.contains(i as usize) by {
                    if i < index { assert(w0[i] == 0); let p = choose|p: int| 0 <= p < r0.len() && r0[p] == i as usize; assert(ready@[p] == i as usize); } else { assert(ready@[r0.len() as int] == index); }
                }
            }
            index += 1;
        }
        proof { lemma_bld_done(cs, doc, waiting@, dependents@, ready@); }

        let ordered: Vec<usize> = Vec::with_capacity(changes.len());

        Self {
            changes,
            waiting,
            dependents,
            ready,
            ordered,
        }
    }

    fn step(mut self, doc: Ghost<ISet<int>>) -> (r: ControlFlow<PreparedChanges, Self>)
        requires pre_ok(self, doc@),
        ensures match r {
            ControlFlow::Break(p) => ordered_ok(self.changes@, doc@, p.ordered@) && maximal(self.changes@, doc@, p.ordered@),
            ControlFlow::Continue(s) => pre_ok(s, doc@) && s.changes == self.changes && s.ordered@.len() == self.ordered@.len() + 1 && s.ordered@.len() <= self.changes@.len(),
        },
    {
        let ghost s0 = self; let ghost cs = self.changes@; let ghost d = doc@;
        let Some(index) = self.ready.pop_front() else {
            proof { assert(s0.ready@ =~= Seq::empty()); assert(self.changes.len() == cs.len()); lemma_pr_done(cs, d, s0.waiting@, s0.dependents@, s0.ordered@); }
            return ControlFlow::Break(self.finish());
        };
        proof {
            assert(s0.ready@ =~= seq![index] + self.ready@);
            lemma_vis_start(cs, d, s0.waiting@, s0.dependents@, self.ready@, s0.ordered@, index);
        }

        let change = &self.changes[index];
        // CHANGE [Q2].
        self.ordered.push(index);
        let ghost hx = chash(cs[index as int]); let ghost b = blocking(cs, d, self.ordered@); let ghost l0 = waiters(s0.dependents@, hx);
        proof { reveal(pr_inv); }

        if let Some(dependents) = self.dependents.remove(&change.hash()) {
            assert(dependents@ == l0);
            // CHANGE [Q3].
            let mut p: usize = 0;
            while p < dependents.len()
                invariant 0 <= p <= dependents@.len(), dependents@ == l0, cs == self.changes@, self.changes == s0.changes, self.ordered@ == s0.ordered@.push(index), self.dependents@ == s0.dependents@.remove(hx),
                    self.waiting@.len() == cs.len(), forall|k: int| 0 <= k < l0.len() ==> #[trigger] l0[k] < cs.len(),
                    vis_inv(cs, b, self.waiting@, l0, p as int, self.ordered@ + self.ready@),
                decreases dependents@.len() - p
            {
                let dependent = dependents[p];
                let ghost w1 = self.waiting@; let ghost r1 = self.ready@;
                proof { assert(l0[p as int] < cs.len()); reveal(vis_inv); lemma_occ_skip(l0, p as int, dependent as int); }
                // CHANGE [Q8].
                let n = self.waiting[dependent]; self.waiting.set(dependent, n - 1);

                if self.waiting[dependent] == 0 {
                    self.ready.push_back(dependent);
                    proof { assert(self.ordered@ + self.ready@ =~= (self.ordered@ + r1).push(dependent)); }
                }
                proof { lemma_vis_step(cs, b, w1, l0, p as int, self.ordered@ + r1, self.waiting@, self.ordered@ + self.ready@); }
                p += 1;
            }
        } else {
            proof { assert(self.dependents@ =~= s0.dependents@.remove(hx)); assert(l0.len() == 0); }
        }
        proof { lemma_vis_end(cs, d, s0.waiting@, s0.dependents@, s0.ready@, s0.ordered@, self.waiting@, self.dependents@, self.ready@, self.ordered@, l0, hx); }

        ControlFlow::Continue(self)
    }

    #[verifier::loop_isolation(false)]
    fn run(mut self, doc: Ghost<ISet<int>>) -> (r: PreparedChanges)
        requires pre_ok(self, doc@), self.ordered@.len() <= self.changes@.len(),
        ensures ordered_ok(self.changes@, doc@, r.ordered@), maximal(self.changes@, doc@, r.ordered@),
    {
        let ghost cs = self.changes;
        loop
            invariant pre_ok(self, doc@), self.changes == cs, self.ordered@.len() <= cs@.len(),
            decreases cs@.len() - self.ordered@.len()
        {
            match self.step(doc) {
                ControlFlow::Continue(next) => self = next,
                ControlFlow::Break(result) => return result,
            }
        }
    }

    fn finish(self) -> (r: PreparedChanges)
        ensures r.ordered == self.ordered,
    {
        PreparedChanges {
            ordered: self.ordered,
        }
    }
}

// =====================================================================================
// ChangeBatch and StagedChanges
// =====================================================================================
pub(crate) struct ChangeBatch { pub changes: Vec<Change>, pub hashes: HashSet<ChangeHash> }
pub(crate) open spec fn batch_ok(b: ChangeBatch) -> bool { set_ok(b.changes@, b.hashes@) }

pub fn bytes_eq(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool) ensures r == (a@ == b@), {
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len() invariant 0 <= i <= a.len(), a.len() == b.len(), forall|j: int| 0 <= j < i ==> a@[j] == b@[j], decreases a.len() - i,
    { if a[i] != b[i] { return false; } i += 1; }
    assert(a@ =~= b@);
    true
}
pub open spec fn has_seq(v: Seq<Change>, h: ChangeHash) -> bool { exists|i: int| 0 <= i < v.len() && same_seq(chash(#[trigger] v[i]), h) }
// CHANGE [Q1]: replaces the lookups in the sets of (actor, seq) pairs: does one of `changes` have this actor and number?
pub fn seq_taken(changes: &Vec<Change>, change: &Change) -> (r: bool) requires chgs_ok(changes@), change_ok(*change), ensures r == has_seq(changes@, chash(*change)), {
    let mut i = 0;
    while i < changes.len()
        invariant 0 <= i <= changes@.len(), chgs_ok(changes@), change_ok(*change), forall|j: int| 0 <= j < i ==> !same_seq(chash(#[trigger] changes@[j]), chash(*change)),
        decreases changes@.len() - i
    {
        let c = &changes[i];
        assert(change_ok(changes@[i as int]));
        if c.seq() == change.seq() && bytes_eq(&c.actor_id().0, &change.actor_id().0) { return true; }
        i += 1;
    }
    false
}
// adding a change with a new hash and number
proof fn lemma_batch_push(b0: ChangeBatch, b: ChangeBatch, c: Change)
    requires batch_ok(b0), change_ok(c), !has_hash(b0.changes@, chash(c)), !has_seq(b0.changes@, chash(c)), b.changes@ == b0.changes@.push(c), b.hashes@ == b0.hashes@.insert(chash(c)),
    ensures batch_ok(b),
{
    let v = b0.changes@; let w = b.changes@; let n = v.len() as int;
    assert(w[n] == c);
    assert forall|i: int| 0 <= i < n implies v[i] == #[trigger] w[i] by { }
    assert forall|h: ChangeHash| #[trigger] b.hashes@.contains(h) <==> has_hash(w, h) by { lemma_hash_push(v, c, h); assert(b0.hashes@.contains(h) <==> has_hash(v, h)); }
    assert forall|i: int| 0 <= i < w.len() implies change_ok(#[trigger] w[i]) by { if i < n { assert(change_ok(v[i])); } }
    assert forall|i: int, j: int| 0 <= i < w.len() && 0 <= j < w.len() && chash(#[trigger] w[i]) == chash(#[trigger] w[j]) implies i == j by { if i < n { assert(w[i] == v[i]); } if j < n { assert(w[j] == v[j]); } }
    assert forall|i: int, j: int| 0 <= i < w.len() && 0 <= j < w.len() && same_seq(chash(#[trigger] w[i]), chash(#[trigger] w[j])) implies i == j by { if i < n { assert(w[i] == v[i]); } if j < n { assert(w[j] == v[j]); } }
}
impl ChangeBatch {
    pub(crate) fn new() -> (r: Self)
        ensures batch_ok(r), r.changes@.len() == 0,
    {
        Self {
            changes: Vec::new(),
            hashes: HashSet::new(),
        }
    }

    pub(crate) fn push(&mut self, change: Change) -> (r: Result<(), AutomergeError>)
        requires batch_ok(*old(self)), change_ok(change),
        ensures batch_ok(*final(self)),
            r is Ok ==> forall|h: ChangeHash| #[trigger] has_hash(final(self).changes@, h) <==> has_hash(old(self).changes@, h) || h == chash(change),
            !has_hash(old(self).changes@, chash(change)) && !has_seq(old(self).changes@, chash(change)) ==> r is Ok && final(self).changes@ == old(self).changes@.push(change),
    {
        let hash = change.hash();
        if self.hashes.contains(&hash) {
            return Ok(());
        }

        // CHANGE [Q1].
        if seq_taken(&self.changes, &change) {
            return Err(AutomergeError::DuplicateSeqNumber);
        }

        let ghost b0 = *self;
        self.hashes.insert(hash);
        self.changes.push(change);
        proof { lemma_batch_push(b0, *self, change); assert forall|h: ChangeHash| has_hash(self.changes@, h) <==> has_hash(b0.changes@, h) || h == chash(change) by { lemma_hash_push(b0.changes@, change, h); } }
        Ok(())
    }
}

impl StagedChanges {
    pub(crate) fn prepare(&self, applied: &ChangeGraph) -> (r: PreparedChanges)
        requires staged_ok(*self), g_inv(*applied), forall|i: int| 0 <= i < self.changes@.len() ==> !cg_doc(*applied).contains(rank(chash(#[trigger] self.changes@[i]))),
        ensures ordered_ok(self.changes@, cg_doc(*applied), r.ordered@), maximal(self.changes@, cg_doc(*applied), r.ordered@),
    {
        Preparation::new(self, applied).run(Ghost(cg_doc(*applied)))
    }

    pub(crate) fn is_empty(&self) -> (r: bool)
        ensures r == (self.changes@.len() == 0),
    {
        self.changes.is_empty()
    }

    /// Remove staged changes at or after an incompatible actor sequence,
    /// together with changes which transitively depend on that branch.
    // What is proved here: the queue stays well formed and only loses changes. Which ones it loses is not proved.
    pub(crate) fn remove_actor_branch_from(&mut self, actor: &ActorId, seq: u64)
        requires staged_ok(*old(self)),
        ensures staged_ok(*final(self)), forall|h: ChangeHash| #[trigger] has_hash(final(self).changes@, h) ==> has_hash(old(self).changes@, h),
    {
        // CHANGE [Q3]: filter/map/collect -> loops, here and below. `to_remove` starts with the same hashes, in queue order.
        let mut removed: HashSet<ChangeHash> = HashSet::new();
        let mut to_remove: VecDeque<ChangeHash> = VecDeque::new();
        let mut dependents: HashMap<ChangeHash, Vec<ChangeHash>> = HashMap::new();
        let mut i: usize = 0;
        while i < self.changes.len()
            invariant 0 <= i <= self.changes@.len(), *self == *old(self),
            decreases self.changes@.len() - i
        {
            let change = &self.changes[i];
            if bytes_eq(&change.actor_id().0, &actor.0) && change.seq() >= seq {
                removed.insert(change.hash());
                to_remove.push_back(change.hash());
            }
            let deps = change.deps();
            let mut k: usize = 0;
            while k < deps.len()
                invariant 0 <= k <= deps@.len(),
                decreases deps@.len() - k
            {
                // CHANGE [Q4].
                let mut list = match dependents.remove(&deps[k]) { Some(v) => v, None => Vec::new() };
                list.push(change.hash());
                dependents.insert(deps[k], list);
                k += 1;
            }
            i += 1;
        }

        while let Some(hash) = to_remove.pop_front()
            invariant *self == *old(self),
            decreases dependents@.len(), to_remove@.len(),
        {
            if let Some(children) = dependents.remove(&hash) {
                let mut k: usize = 0;
                while k < children.len()
                    invariant 0 <= k <= children@.len(),
                    decreases children@.len() - k
                {
                    let child = children[k];
                    if removed.insert(child) {
                        to_remove.push_back(child);
                    }
                    k += 1;
                }
            }
        }

        // CHANGE [Q6].
        self.retain_not(&removed);
    }

    pub(crate) fn extend(&mut self, batch: ChangeBatch)
        requires staged_ok(*old(self)), batch_ok(batch),
            forall|i: int| 0 <= i < batch.changes@.len() ==> !has_hash(old(self).changes@, chash(#[trigger] batch.changes@[i])) && !has_seq(old(self).changes@, chash(batch.changes@[i])),
        ensures staged_ok(*final(self)), final(self).changes@ == old(self).changes@ + batch.changes@,
    {
        let ghost s0 = *self; let ghost add = batch.changes@;
        // CHANGE [Q3]: `for c in batch.changes` -> the changes are taken from the front one by one. CHANGE [Q1]: the two
        // debug assertions are proved instead (preconditions of lemma_batch_push).
        let mut rest = batch.changes;
        let ghost mut k: int = 0;
        while rest.len() > 0
            invariant 0 <= k <= add.len(), rest@ == add.skip(k), staged_ok(*self), self.changes@ == s0.changes@ + add.take(k), batch_ok(batch), add == batch.changes@,
                forall|i: int| 0 <= i < add.len() ==> !has_hash(s0.changes@, chash(#[trigger] add[i])) && !has_seq(s0.changes@, chash(add[i])),
            decreases rest@.len()
        {
            let c = rest.remove(0);
            let ghost s1 = *self;
            proof {
                assert(c == add[k]); assert(change_ok(add[k]));
                let v = s1.changes@; let h = chash(c);
                assert forall|i: int| 0 <= i < v.len() implies chash(#[trigger] v[i]) != h && !same_seq(chash(v[i]), h) by {
                    if i < s0.changes@.len() { assert(v[i] == s0.changes@[i]); } else { assert(v[i] == add[i - s0.changes@.len()]); }
                }
            }
            self.hashes.insert(c.hash());
            self.changes.push(c);
            proof {
                lemma_batch_push(ChangeBatch { changes: s1.changes, hashes: s1.hashes }, ChangeBatch { changes: self.changes, hashes: self.hashes }, c);
                assert(rest@ =~= add.skip(k + 1)); assert(self.changes@ =~= s0.changes@ + add.take(k + 1));
                k = k + 1;
            }
        }
        proof { assert(add.take(k) =~= add); }
    }

    /// Remove successfully applied changes from staging and its indexes.
    ///
    /// Preserves other entries and their order, including dependents of completed
    /// changes. Hashes absent from staging are ignored. The caller establishes
    /// successful application before calling this method.
    pub(crate) fn remove_completed(&mut self, completed: &HashSet<ChangeHash>)
        requires staged_ok(*old(self)),
        ensures staged_ok(*final(self)), forall|h: ChangeHash| #[trigger] has_hash(final(self).changes@, h) <==> has_hash(old(self).changes@, h) && !completed@.contains(h),
    {
        if completed.is_empty() {
            proof { assert(completed@ =~= Set::empty()); }
            return;
        }

        let ghost v0 = self.changes@;
        // CHANGE [Q6].
        self.retain_not(completed);
        proof { assert forall|h: ChangeHash| has_hash(self.changes@, h) <==> has_hash(v0, h) && !completed@.contains(h) by { } }
    }
    // CHANGE [Q6]: `self.changes.retain(|change| ..)` with a closure that edits the index -> a loop that takes the changes
    // from the front and keeps the ones the closure answers `true` for, in order.
    fn retain_not(&mut self, gone: &HashSet<ChangeHash>)
        requires staged_ok(*old(self)),
        ensures staged_ok(*final(self)), forall|h: ChangeHash| #[trigger] has_hash(final(self).changes@, h) <==> has_hash(old(self).changes@, h) && !gone@.contains(h),
    {
        let ghost cs = self.changes@; let ghost s0 = *self;
        let mut rest: Vec<Change> = Vec::new();
        std::mem::swap(&mut rest, &mut self.changes);
        let ghost mut k: int = 0;
        let ghost mut at: Seq<int> = Seq::empty();    // where each kept change stood
        while rest.len() > 0
            invariant 0 <= k <= cs.len(), rest@ == cs.skip(k), cs == s0.changes@, staged_ok(s0), at.len() == self.changes@.len(),
                forall|p: int| 0 <= p < at.len() ==> 0 <= #[trigger] at[p] < k && self.changes@[p] == cs[at[p]] && !gone@.contains(chash(cs[at[p]])),
                forall|p: int, q: int| 0 <= p < q < at.len() ==> #[trigger] at[p] < #[trigger] at[q],
                forall|i: int| 0 <= i < k && !gone@.contains(chash(#[trigger] cs[i])) ==> exists|p: int| 0 <= p < at.len() && #[trigger] at[p] == i,
                forall|h: ChangeHash| #[trigger] self.hashes@.contains(h) <==> has_hash(cs, h) && !(gone@.contains(h) && exists|i: int| 0 <= i < k && chash(#[trigger] cs[i]) == h),
            decreases rest@.len()
        {
            let change = rest.remove(0);
            assert(change == cs[k]);
            let hash = change.hash();
            let ghost at0 = at; let ghost hs0 = self.hashes@;
            if !gone.contains(&hash) {
                self.changes.push(change);
                proof { at = at.push(k); assert(at[at0.len() as int] == k); }
            } else {
                self.hashes.remove(&hash);
            }
            proof {
                assert(rest@ =~= cs.skip(k + 1));
                assert forall|i: int| 0 <= i < k + 1 && !gone@.contains(chash(#[trigger] cs[i])) implies exists|p: int| 0 <= p < at.len() && #[trigger] at[p] == i by {
                    if i < k { let p = choose|p: int| 0 <= p < at0.len() && #[trigger] at0[p] == i; assert(at[p] == i); } else { assert(at[at0.len() as int] == k); }
                }
                assert forall|h: ChangeHash| #[trigger] self.hashes@.contains(h) <==> has_hash(cs, h) && !(gone@.contains(h) && exists|i: int| 0 <= i < k + 1 && chash(#[trigger] cs[i]) == h) by {
                    assert(hs0.contains(h) <==> has_hash(cs, h) && !(gone@.contains(h) && exists|i: int| 0 <= i < k && chash(#[trigger] cs[i]) == h));
                    if h == hash { assert(chash(cs[k]) == h); }
                }
                k = k + 1;
            }
        }
        proof {
            let v = self.changes@;
            assert forall|h: ChangeHash| has_hash(v, h) <==> has_hash(cs, h) && !gone@.contains(h) by {
                if has_hash(v, h) { let p = choose|p: int| 0 <= p < v.len() && chash(#[trigger] v[p]) == h; assert(at[p] < k); assert(chash(cs[at[p]]) == h); }
                if has_hash(cs, h) && !gone@.contains(h) { let i = choose|i: int| 0 <= i < cs.len() && chash(#[trigger] cs[i]) == h; let p = choose|p: int| 0 <= p < at.len() && #[trigger] at[p] == i; assert(chash(v[p]) == h); }
            }
            assert forall|h: ChangeHash| #[trigger] self.hashes@.contains(h) <==> has_hash(v, h) by { assert(has_hash(v, h) <==> has_hash(cs, h) && !gone@.contains(h)); }
            assert forall|p: int| 0 <= p < v.len() implies change_ok(#[trigger] v[p]) by { assert(at[p] < k); assert(change_ok(cs[at[p]])); }
            assert forall|p: int, q: int| 0 <= p < v.len() && 0 <= q < v.len() && chash(#[trigger] v[p]) == chash(#[trigger] v[q]) implies p == q by { assert(v[p] == cs[at[p]] && v[q] == cs[at[q]]); assert(at[p] == at[q]); }
            assert forall|p: int, q: int| 0 <= p < v.len() && 0 <= q < v.len() && same_seq(chash(#[trigger] v[p]), chash(#[trigger] v[q])) implies p == q by { assert(v[p] == cs[at[p]] && v[q] == cs[at[q]]); assert(at[p] == at[q]); }
        }
    }
}
} // verus!
