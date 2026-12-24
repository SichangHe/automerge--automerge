// Automerge methods that only read the document (automerge.rs), copied and proved.
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;
use std::collections::{BTreeSet, HashMap, HashSet};
use crate::model as M;
use crate::hash::*;
use crate::conform::*;
use crate::graph::{ChangeGraph, cg_doc, g_inv, is_head};
use crate::staging::*;

verus! {
broadcast use {vstd::std_specs::hash::group_hash_axioms, group_hash, group_hlt, axiom_hash_key, lemma_obeys_eq, group_wf};

// the model's heads are the stored changes nobody depends on
proof fn lemma_heads(hs: Seq<ChangeHash>, v: Seq<ChangeHash>)
    requires forall|h: ChangeHash| v.contains(h) <==> is_head(hs, h),
    ensures vset(v) == M::heads(gdeps(), vset(hs)),
{
    let m = M::heads(gdeps(), vset(hs));
    assert forall|x: int| vset(v).contains(x) <==> m.contains(x) by {
        if vset(v).contains(x) {
            let i = choose|i: int| 0 <= i < v.len() && rank(#[trigger] v[i]) == x; let h = v[i];
            assert(v.contains(h)); assert(is_head(hs, h));
            if exists|c2: int| vset(hs).contains(c2) && #[trigger] gdeps()(c2).contains(x) {
                let c2 = choose|c2: int| vset(hs).contains(c2) && #[trigger] gdeps()(c2).contains(x);
                let j = choose|j: int| 0 <= j < hs.len() && rank(#[trigger] hs[j]) == c2;
                assert(vset(hdeps(hs[j])).contains(rank(h)));
            }
        }
        if m.contains(x) {
            let i = choose|i: int| 0 <= i < hs.len() && rank(#[trigger] hs[i]) == x; let h = hs[i];
            assert forall|j: int| 0 <= j < hs.len() implies !hdeps(#[trigger] hs[j]).contains(h) by {
                if hdeps(hs[j]).contains(h) { assert(vset(hs).contains(rank(hs[j]))); assert(gdeps()(rank(hs[j])).contains(x)); }
            }
            assert(is_head(hs, h)); assert(v.contains(h));
        }
    }
    assert(vset(v) =~= m);
}
// CHANGE [D1]: collecting a HashSet into a Vec and sorting it -> sorted insertion while iterating (as in C10).
fn sorted_from(s: &HashSet<ChangeHash>) -> (r: Vec<ChangeHash>)
    ensures sorted_strict(r@), forall|h: ChangeHash| r@.contains(h) <==> s@.contains(h),
{
    let mut r: Vec<ChangeHash> = Vec::new();
    proof { lemma_inv_set(s); }
    let m = s.iter();
    let ghost all = m.remaining().unref();
    for h in iter: m
        invariant sorted_strict(r@), all == iter.seq().unref(), forall|x: int| #[trigger] vset(r@).contains(x) <==> vset(all.take(iter.index() as int)).contains(x),
    {
        let ghost k = iter.index() as int;
        proof { assert(all.take(k + 1) =~= all.take(k).push(*h)); lemma_vset_push(all.take(k), *h); }
        insert_unique(&mut r, *h);
    }
    proof {
        assert(all.take(all.len() as int) =~= all);
        assert forall|h: ChangeHash| r@.contains(h) <==> s@.contains(h) by { lemma_vset_has(r@, h); lemma_vset_has(all, h); assert(all.to_set().contains(h) == all.contains(h)); }
    }
    r
}

// ---- missing_deps_from: the model's `walk` is `reach` over the dependencies of queued changes that are not applied
pub open spec fn qdeps(d: M::Deps, s: ISet<int>, q: ISet<int>) -> M::Deps { |y: int| if q.contains(y) { d(y).difference(s) } else { ISet::<int>::empty() } }
proof fn lemma_walk(d: M::Deps, s: ISet<int>, q: ISet<int>, st: ISet<int>, k: nat)
    ensures M::walk(d, s, q, st, k) == M::reach(qdeps(d, s, q), st.difference(s), k), decreases k,
{
    if k > 0 {
        lemma_walk(d, s, q, st, (k - 1) as nat);
        let r = M::walk(d, s, q, st, (k - 1) as nat); let e = qdeps(d, s, q);
        assert forall|x: int| M::walk(d, s, q, st, k).contains(x) <==> M::reach(e, st.difference(s), k).contains(x) by {
            if exists|y: int| r.contains(y) && q.contains(y) && #[trigger] d(y).contains(x) && !s.contains(x) {
                let y = choose|y: int| r.contains(y) && q.contains(y) && #[trigger] d(y).contains(x) && !s.contains(x);
                assert(r.contains(y) && e(y).contains(x));
            }
            if exists|y: int| r.contains(y) && #[trigger] e(y).contains(x) {
                let y = choose|y: int| r.contains(y) && #[trigger] e(y).contains(x);
                assert(r.contains(y) && q.contains(y) && d(y).contains(x) && !s.contains(x));
            }
        }
        assert(M::walk(d, s, q, st, k) =~= M::reach(e, st.difference(s), k));
    }
}
pub open spec fn opt_seq(o: Option<Vec<ChangeHash>>) -> Seq<ChangeHash> { match o { Some(v) => v@, None => Seq::empty() } }
// `seen` are visited, `stack` still to visit
#[verifier::opaque]
pub open spec fn md_inv(doc: ISet<int>, q: ISet<int>, st: ISet<int>, seen: Set<ChangeHash>, stack: Seq<ChangeHash>, missing: Set<ChangeHash>) -> bool {
    let w = M::walk(gdeps(), doc, q, st, N() as nat);
    &&& forall|h: ChangeHash| #[trigger] seen.contains(h) ==> w.contains(rank(h)) && !doc.contains(rank(h))
    &&& forall|h: ChangeHash| #[trigger] stack.contains(h) ==> w.contains(rank(h)) || doc.contains(rank(h))
    &&& forall|h: ChangeHash| #[trigger] st.contains(rank(h)) ==> doc.contains(rank(h)) || seen.contains(h) || stack.contains(h)
    &&& forall|h: ChangeHash, x: ChangeHash| #[trigger] seen.contains(h) && q.contains(rank(h)) && #[trigger] hdeps(h).contains(x) ==> doc.contains(rank(x)) || seen.contains(x) || stack.contains(x)
    &&& forall|h: ChangeHash| #[trigger] missing.contains(h) <==> seen.contains(h) && !q.contains(rank(h))
}
proof fn lemma_md_start(doc: ISet<int>, q: ISet<int>, start: Seq<ChangeHash>) requires M::wf(gdeps(), N()), ensures md_inv(doc, q, vset(start), Set::empty(), start, Set::empty()), {
    reveal(md_inv);
    let st = vset(start); let e = qdeps(gdeps(), doc, q);
    lemma_walk(gdeps(), doc, q, st, N() as nat);
    lemma_reach_ge(e, st.difference(doc), N() as nat);
}
proof fn lemma_md_skip(doc: ISet<int>, q: ISet<int>, st: ISet<int>, seen: Set<ChangeHash>, rest: Seq<ChangeHash>, h: ChangeHash, missing: Set<ChangeHash>)
    requires md_inv(doc, q, st, seen, rest.push(h), missing), doc.contains(rank(h)) || seen.contains(h), ensures md_inv(doc, q, st, seen, rest, missing),
{
    reveal(md_inv);
    assert forall|x: ChangeHash| #[trigger] rest.push(h).contains(x) <==> (rest.contains(x) || x == h) by { lemma_has_push(rest, h, x); }
    assert forall|x: ChangeHash| #[trigger] rest.contains(x) implies rest.push(h).contains(x) by { lemma_has_push(rest, h, x); }
}
proof fn lemma_has_push(s: Seq<ChangeHash>, h: ChangeHash, x: ChangeHash) ensures s.push(h).contains(x) <==> (s.contains(x) || x == h), {
    if s.push(h).contains(x) { let i = choose|i: int| 0 <= i < s.push(h).len() && s.push(h)[i] == x; if i < s.len() { assert(s[i] == x); } }
    if s.contains(x) { let i = choose|i: int| 0 <= i < s.len() && s[i] == x; assert(s.push(h)[i] == x); }
    assert(s.push(h)[s.len() as int] == h);
}
// visiting `h`: if it is queued its dependencies go on the stack, otherwise it is missing
proof fn lemma_md_visit(doc: ISet<int>, q: ISet<int>, st: ISet<int>, seen: Set<ChangeHash>, rest: Seq<ChangeHash>, h: ChangeHash, missing: Set<ChangeHash>, stack: Seq<ChangeHash>, missing2: Set<ChangeHash>)
    requires md_inv(doc, q, st, seen, rest.push(h), missing), !doc.contains(rank(h)), M::wf(gdeps(), N()), M::bounded(q, N()),
        q.contains(rank(h)) ==> missing2 == missing && forall|x: ChangeHash| #[trigger] stack.contains(x) <==> rest.contains(x) || hdeps(h).contains(x),
        !q.contains(rank(h)) ==> missing2 == missing.insert(h) && stack == rest,
    ensures md_inv(doc, q, st, seen.insert(h), stack, missing2),
{
    reveal(md_inv);
    let old = rest.push(h); let s2 = seen.insert(h); let w = M::walk(gdeps(), doc, q, st, N() as nat);
    assert forall|x: ChangeHash| #[trigger] old.contains(x) <==> (rest.contains(x) || x == h) by { lemma_has_push(rest, h, x); }
    assert(old.contains(h));
    let e = qdeps(gdeps(), doc, q);
    assert(M::wf(e, N())) by { assert forall|c: int, x: int| #[trigger] e(c).contains(x) implies 0 <= x && x < c by { assert(gdeps()(c).contains(x)); } }
    lemma_walk(gdeps(), doc, q, st, N() as nat);
    assert(M::bounded(st.difference(doc), N()) ==> M::closed(e, w)) by { if M::bounded(st.difference(doc), N()) { lemma_closure_closed(e, N(), st.difference(doc)); } }
    assert forall|x: ChangeHash| #[trigger] stack.contains(x) implies w.contains(rank(x)) || doc.contains(rank(x)) by {
        if !rest.contains(x) && !doc.contains(rank(x)) {
            assert(gdeps()(rank(h)).contains(rank(x))); assert(e(rank(h)).contains(rank(x)));
            lemma_walk_step(doc, q, st, rank(h), rank(x));
        } else if rest.contains(x) { assert(old.contains(x)); }
    }
    assert forall|x: ChangeHash| #[trigger] st.contains(rank(x)) implies doc.contains(rank(x)) || s2.contains(x) || stack.contains(x) by { assert(doc.contains(rank(x)) || seen.contains(x) || old.contains(x)); }
    assert forall|y: ChangeHash, x: ChangeHash| #[trigger] s2.contains(y) && q.contains(rank(y)) && #[trigger] hdeps(y).contains(x) implies doc.contains(rank(x)) || s2.contains(x) || stack.contains(x) by {
        if y != h { assert(seen.contains(y)); assert(doc.contains(rank(x)) || seen.contains(x) || old.contains(x)); }
    }
}
proof fn lemma_walk_step(doc: ISet<int>, q: ISet<int>, st: ISet<int>, y: int, x: int)
    requires M::wf(gdeps(), N()), M::walk(gdeps(), doc, q, st, N() as nat).contains(y), q.contains(y), gdeps()(y).contains(x), !doc.contains(x), M::bounded(q, N()),
    ensures M::walk(gdeps(), doc, q, st, N() as nat).contains(x),
{
    // only members of `st` below N matter: ranks are below N
    let e = qdeps(gdeps(), doc, q); let n = N(); let s0 = st.difference(doc); let sb = ISet::new(|z: int| s0.contains(z) && 0 <= z < n);
    lemma_walk(gdeps(), doc, q, st, n as nat);
    lemma_reach_split(e, s0, sb, n, n as nat);
    assert(M::wf(e, n)) by { assert forall|c: int, z: int| #[trigger] e(c).contains(z) implies 0 <= z && z < c by { assert(gdeps()(c).contains(z)); } }
    lemma_closure_closed(e, n, sb);
    assert(e(y).contains(x));
    assert(M::reach(e, sb, n as nat).contains(y));
    assert(M::reach(e, sb, n as nat).contains(x));
}
// numbers outside [0, n) have no edges here, so they add nothing but themselves
proof fn lemma_reach_split(e: M::Deps, s: ISet<int>, sb: ISet<int>, n: int, k: nat)
    requires sb == ISet::new(|z: int| s.contains(z) && 0 <= z < n), forall|y: int, x: int| #[trigger] e(y).contains(x) ==> 0 <= y < n && 0 <= x < n,
    ensures forall|x: int| 0 <= x < n ==> (M::reach(e, s, k).contains(x) <==> M::reach(e, sb, k).contains(x)), decreases k,
{
    if k > 0 {
        lemma_reach_split(e, s, sb, n, (k - 1) as nat);
        let r = M::reach(e, s, (k - 1) as nat); let rb = M::reach(e, sb, (k - 1) as nat);
        assert forall|x: int| 0 <= x < n implies (M::reach(e, s, k).contains(x) <==> M::reach(e, sb, k).contains(x)) by {
            if M::reach(e, s, k).contains(x) && !r.contains(x) { let y = choose|y: int| r.contains(y) && #[trigger] e(y).contains(x); assert(rb.contains(y)); }
            if M::reach(e, sb, k).contains(x) && !rb.contains(x) { let y = choose|y: int| rb.contains(y) && #[trigger] e(y).contains(x); assert(r.contains(y)); }
        }
    }
}
proof fn lemma_md_end(doc: ISet<int>, q: ISet<int>, start: Seq<ChangeHash>, seen: Set<ChangeHash>, stack: Seq<ChangeHash>, missing: Set<ChangeHash>)
    requires md_inv(doc, q, vset(start), seen, stack, missing), stack.len() == 0,
    ensures rset(missing) == M::missing(gdeps(), N(), doc, q, vset(start)),
{
    reveal(md_inv);
    let st = vset(start); let w = M::walk(gdeps(), doc, q, st, N() as nat); let e = qdeps(gdeps(), doc, q);
    let t = rset(seen);
    lemma_walk(gdeps(), doc, q, st, N() as nat);
    assert(st.difference(doc).subset_of(t)) by {
        assert forall|x: int| st.difference(doc).contains(x) implies t.contains(x) by { let i = choose|i: int| 0 <= i < start.len() && rank(#[trigger] start[i]) == x; assert(st.contains(rank(start[i]))); assert(seen.contains(start[i])); }
    }
    assert(M::closed(e, t)) by {
        assert forall|c: int, x: int| t.contains(c) && #[trigger] e(c).contains(x) implies t.contains(x) by {
            let h = choose|h: ChangeHash| #[trigger] seen.contains(h) && rank(h) == c;
            assert(gdeps()(rank(h)).contains(x));
            let hd = hdeps(h); let i = choose|i: int| 0 <= i < hd.len() && rank(#[trigger] hd[i]) == x;
            assert(hdeps(h).contains(hd[i])); assert(seen.contains(hd[i]));
        }
    }
    lemma_reach_sub(e, st.difference(doc), N() as nat, t);
    assert forall|x: int| rset(missing).contains(x) <==> M::missing(gdeps(), N(), doc, q, st).contains(x) by {
        if rset(missing).contains(x) { let h = choose|h: ChangeHash| #[trigger] missing.contains(h) && rank(h) == x; assert(seen.contains(h)); }
        if w.contains(x) && !q.contains(x) { let h = choose|h: ChangeHash| #[trigger] seen.contains(h) && rank(h) == x; assert(missing.contains(h)); }
    }
    assert(rset(missing) =~= M::missing(gdeps(), N(), doc, q, st));
}

impl Automerge {
    /// Get the heads of this document.
    pub fn get_heads(&self) -> (r: Vec<ChangeHash>)
        requires a_wf(*self),
        ensures vset(r@) == M::heads(a_deps(*self), a_doc(*self)), sorted_strict(r@),
    {
        proof { reveal(a_fields); }
        // CHANGE [D1]: collect and sort_unstable.
        let deps = sorted_from(&self.deps);
        proof { lemma_heads(self.change_graph.hashes@, deps@); }
        deps
    }

    pub(crate) fn has_change(&self, head: &ChangeHash) -> (r: bool)
        requires a_wf(*self),
        ensures r == a_doc(*self).contains(rank(*head)),
    {
        proof { reveal(a_fields); }
        self.change_graph.has_change(head)
    }

    /// The first hash on each path back from `start` which is neither applied nor queued,
    /// traversing through the dependencies of queued changes on the way.
    // CHANGE [C7]: takes the Option<Vec> (the peer's heads) instead of an iterator over it.
    pub(crate) fn missing_deps_from(&self, start: &Option<Vec<ChangeHash>>) -> (r: Vec<ChangeHash>)
        requires a_wf(*self),
        ensures vset(r@) == M::missing(a_deps(*self), a_n(*self), a_doc(*self), a_queue(*self), abs_opt_set(*start)), sorted_strict(r@),
    {
        proof { reveal(a_fields); }
        // CHANGE [D2]: the map holds positions in `staged.changes` instead of references; collect -> loop.
        let mut queued_changes: HashMap<ChangeHash, usize> = HashMap::new();
        let ghost cs = self.staged.changes@; let ghost doc = a_doc(*self); let ghost q = a_queue(*self); let ghost st = abs_opt_set(*start);
        let mut i = 0;
        while i < self.staged.changes.len()
            invariant 0 <= i <= cs.len(), cs == self.staged.changes@, distinct(cs),
                forall|h: ChangeHash| #[trigger] queued_changes@.contains_key(h) <==> exists|k: int| 0 <= k < i && chash(#[trigger] cs[k]) == h,
                forall|h: ChangeHash| #[trigger] queued_changes@.contains_key(h) ==> queued_changes@[h] < cs.len() && chash(cs[queued_changes@[h] as int]) == h,
            decreases cs.len() - i
        {
            let change = &self.staged.changes[i];
            let ghost before = queued_changes@;
            queued_changes.insert(change.hash(), i);
            proof {
                assert forall|h: ChangeHash| #[trigger] queued_changes@.contains_key(h) <==> exists|k: int| 0 <= k < i + 1 && chash(#[trigger] cs[k]) == h by {
                    if before.contains_key(h) { let k = choose|k: int| 0 <= k < i && chash(#[trigger] cs[k]) == h; assert(0 <= k < i + 1 && chash(cs[k]) == h); }
                    if h == change.hash { assert(chash(cs[i as int]) == h); }
                }
            }
            i += 1;
        }
        let ghost qm = queued_changes@;
        proof {
            assert forall|h: ChangeHash| #[trigger] qm.contains_key(h) <==> q.contains(rank(h)) by {
                if q.contains(rank(h)) { let k = choose|k: int| 0 <= k < cs.len() && rank(chash(#[trigger] cs[k])) == rank(h); assert(chash(cs[k]) == h); }
            }
        }

        let mut missing: HashSet<ChangeHash> = HashSet::new();
        let mut seen: HashSet<ChangeHash> = HashSet::new();
        let mut stack: Vec<ChangeHash> = Vec::new();
        let ghost s0 = opt_seq(*start);
        if let Some(v) = start { stack.extend_from_slice(v.as_slice()); }
        proof { assert(stack@ =~= s0); assert(st =~= vset(s0)); lemma_md_start(doc, q, s0); }
        let ghost mut cur = stack@;

        while let Some(hash) = stack.pop()
            invariant cur == stack@, a_wf(*self), doc == a_doc(*self), q == a_queue(*self), qm == queued_changes@, chgs_ok(cs), cs == self.staged.changes@,
                forall|h: ChangeHash| #[trigger] qm.contains_key(h) <==> q.contains(rank(h)),
                forall|h: ChangeHash| #[trigger] qm.contains_key(h) ==> qm[h] < cs.len() && chash(cs[qm[h] as int]) == h,
                md_inv(doc, q, st, seen@, stack@, missing@),
            ensures stack@.len() == 0,
            decreases qm.dom().difference(seen@).len(), stack@.len(),
        {
            let ghost rest = stack@; let ghost seen0 = seen@; let ghost miss0 = missing@;
            proof { assert(cur =~= rest.push(hash)); cur = rest; }
            if self.has_change(&hash) || !seen.insert(hash) {
                proof { assert(seen@ =~= seen0); lemma_md_skip(doc, q, st, seen0, rest, hash, miss0); }
                continue;
            }

            if let Some(change) = queued_changes.get(&hash) {
                let change = &self.staged.changes[*change];
                assert(change_ok(cs[qm[hash] as int]));
                stack.extend_from_slice(change.deps());
                proof {
                    let hd = hdeps(hash);
                    assert(stack@ =~= rest + hd);
                    assert forall|x: ChangeHash| #[trigger] stack@.contains(x) <==> rest.contains(x) || hd.contains(x) by {
                        if rest.contains(x) { let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x; assert(stack@[i] == x); }
                        if hd.contains(x) { let i = choose|i: int| 0 <= i < hd.len() && hd[i] == x; assert(stack@[rest.len() + i] == x); }
                    }
                    let a = qm.dom().difference(seen0); let b = qm.dom().difference(seen@);
                    assert(b =~= a.remove(hash)); assert(a.contains(hash));
                }
            } else {
                missing.insert(hash);
                proof { assert(!qm.contains_key(hash)); assert(!q.contains(rank(hash))); assert(missing@ =~= miss0.insert(hash)); assert(stack@ =~= rest); assert(qm.dom().difference(seen@) =~= qm.dom().difference(seen0)); }
            }
            proof { cur = stack@; lemma_md_visit(doc, q, st, seen0, rest, hash, miss0, stack@, missing@); }
        }

        // CHANGE [D1]: collect and sort.
        let r = sorted_from(&missing);
        proof {
            lemma_md_end(doc, q, s0, seen@, stack@, missing@);
            assert(vset(r@) =~= rset(missing@)) by {
                assert forall|x: int| vset(r@).contains(x) <==> rset(missing@).contains(x) by {
                    if vset(r@).contains(x) { let i = choose|i: int| 0 <= i < r@.len() && rank(#[trigger] r@[i]) == x; assert(r@.contains(r@[i])); }
                    if rset(missing@).contains(x) { let h = choose|h: ChangeHash| #[trigger] missing@.contains(h) && rank(h) == x; assert(r@.contains(h)); }
                }
            }
        }
        r
    }

    /// Filter the changes down to those that are not transitive dependencies of the heads.
    ///
    /// Thus a graph with these heads has not seen the remaining changes.
    pub(crate) fn filter_changes(
        &self,
        heads: &[ChangeHash],
        changes: &mut BTreeSet<ChangeHash>,
    ) -> (r: Result<(), AutomergeError>)
        requires a_wf(*self),
        ensures r is Ok,
            bset(*final(changes)) == bset(*old(changes)).difference(M::closure(a_deps(*self), a_n(*self), vset(heads@).intersect(a_doc(*self)))),
    {
        proof { reveal(a_fields); }
        // CHANGE [D3]: filter/copied/collect -> `known_of`.
        let known = self.known_of(heads);

        self.change_graph.remove_ancestors(changes, known.as_slice());
        proof { assert(vset(known@).intersect(a_doc(*self)) =~= vset(heads@).intersect(a_doc(*self))); }

        Ok(())
    }
    fn known_of(&self, heads: &[ChangeHash]) -> (r: Vec<ChangeHash>)
        requires a_wf(*self), ensures vset(r@) == vset(heads@).intersect(a_doc(*self)),
    {
        let mut r: Vec<ChangeHash> = Vec::new();
        let mut i = 0;
        proof { assert(vset(r@) =~= vset(heads@.take(0)).intersect(a_doc(*self))); }
        while i < heads.len()
            invariant a_wf(*self), 0 <= i <= heads@.len(), vset(r@) == vset(heads@.take(i as int)).intersect(a_doc(*self)),
            decreases heads@.len() - i
        {
            proof { assert(heads@.take(i as int + 1) =~= heads@.take(i as int).push(heads@[i as int])); lemma_vset_push(heads@.take(i as int), heads@[i as int]); lemma_vset_push(r@, heads@[i as int]); }
            if self.has_change(&heads[i]) { r.push(heads[i]); }
            i += 1;
            proof { assert(vset(r@) =~= vset(heads@.take(i as int)).intersect(a_doc(*self))); }
        }
        assert(heads@.take(i as int) =~= heads@);
        r
    }
}
} // verus!
