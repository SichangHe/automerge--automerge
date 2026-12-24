// Applying incoming changes (automerge/apply.rs, automerge/history.rs, actor/table.rs, load_incremental in automerge.rs),
// copied and proved for the change graph, the heads, the actor table and the queue.
//
// CHANGE [P1], everywhere in this file: the operations inside the changes, the authors, the visibility mask and the
// contents of the patch log are left out. Nothing is proved about them, nor that their code does not panic.
use vstd::prelude::*;
use std::collections::HashSet;
use crate::model as M;
use crate::hash::*;
use crate::conform::*;
use crate::builder::{bytes_set, whole};
use crate::graph::*;
use crate::staging::*;

verus! {
broadcast use {vstd::std_specs::hash::group_hash_axioms, group_hash, axiom_hash_key, lemma_obeys_eq, group_wf};

// =====================================================================================
// The actor table
// =====================================================================================
pub struct ActorTable { pub table: Vec<ActorId> }
// The table and the graph agree: one graph slot per actor, no actor twice, and the slot of every stored change is that
// of its author.
pub open spec fn act_ok(t: Seq<ActorId>, g: ChangeGraph) -> bool {
    &&& t.len() == g.seq_index@.len()
    &&& forall|a: int, b: int| 0 <= a < t.len() && 0 <= b < t.len() && (#[trigger] t[a]).0@ == (#[trigger] t[b]).0@ ==> a == b
    &&& forall|i: int| 0 <= i < g.hashes@.len() ==> #[trigger] g.actors@[i] < t.len() && t[g.actors@[i] as int].0@ == hactor(g.hashes@[i])
}
pub open spec fn has_actor(t: Seq<ActorId>, a: Seq<u8>) -> bool { exists|i: int| 0 <= i < t.len() && (#[trigger] t[i]).0@ == a }
// actor slot `a` has at least one change
pub open spec fn used(g: ChangeGraph, a: int) -> bool { g.seq_index@[a]@.len() > 0 }

fn bytes_lt(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    let mut i = 0;
    while i < a.len() && i < b.len() invariant 0 <= i <= a.len(), i <= b.len(), decreases a.len() - i,
    { if a[i] < b[i] { return true; } if a[i] > b[i] { return false; } i += 1; }
    a.len() < b.len()
}
pub(crate) enum ActorInsert { Existing(usize), Inserted(usize) }
impl ActorTable {
    /// Return the index of the [`ActorId`], if present.
    // CHANGE [P2]: binary search -> scan. In a sorted table without duplicates both find the same index.
    pub(crate) fn lookup(&self, actor: &ActorId) -> (r: Option<usize>)
        ensures match r { Some(i) => i < self.table@.len() && self.table@[i as int].0@ == actor.0@, None => !has_actor(self.table@, actor.0@) },
    {
        let mut i = 0;
        while i < self.table.len()
            invariant 0 <= i <= self.table@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.table@[j]).0@ != actor.0@,
            decreases self.table@.len() - i
        { if bytes_eq(&self.table[i].0, &actor.0) { return Some(i); } i += 1; }
        None
    }
    /// Insert the [`ActorId`] into the table.
    // CHANGE [P2]: binary search -> `lookup`, then a scan for the first larger actor. That the table is sorted is not proved
    // (nothing here needs it); what is proved is that the graph is shifted at the same position as the table.
    pub(crate) fn insert(&mut self, actor: ActorId) -> (r: ActorInsert)
        ensures match r {
            ActorInsert::Existing(i) => *final(self) == *old(self) && i < old(self).table@.len() && old(self).table@[i as int].0@ == actor.0@,
            ActorInsert::Inserted(i) => !has_actor(old(self).table@, actor.0@) && i <= old(self).table@.len() && final(self).table@ == old(self).table@.insert(i as int, actor),
        },
    {
        if let Some(i) = self.lookup(&actor) { return ActorInsert::Existing(i); }
        let mut i = 0;
        while i < self.table.len() && bytes_lt(&self.table[i].0, &actor.0)
            invariant 0 <= i <= self.table@.len(), *self == *old(self),
            decreases self.table@.len() - i
        { i += 1; }
        self.table.insert(i, actor);
        ActorInsert::Inserted(i)
    }
}
// CHANGE [P3]: ActorMaintenance::insert for the two fields kept here (graph and table). Takes the change instead of a
// clone of its actor id.
fn insert_actor(actors: &mut ActorTable, graph: &mut ChangeGraph, change: &Change) -> (r: usize)
    requires g_inv(*old(graph)), act_ok(old(actors).table@, *old(graph)), change_ok(*change),
    ensures g_inv(*final(graph)), act_ok(final(actors).table@, *final(graph)), final(graph).hashes == old(graph).hashes,
        has_actor(final(actors).table@, hactor(change.hash)),
        forall|a: Seq<u8>| #[trigger] has_actor(old(actors).table@, a) ==> has_actor(final(actors).table@, a),
        // an actor without changes is the new one or had none before
        forall|b: int| #![trigger final(actors).table@[b]] 0 <= b < final(actors).table@.len() && !used(*final(graph), b) ==>
            final(actors).table@[b].0@ == hactor(change.hash) || exists|a: int| 0 <= a < old(actors).table@.len() && !used(*old(graph), a) && (#[trigger] old(actors).table@[a]).0@ == final(actors).table@[b].0@,
{
    let ghost t0 = actors.table@; let ghost g0 = *graph;
    let mut id: Vec<u8> = Vec::new();
    id.extend_from_slice(change.actor_id().0.as_slice());
    let actor = ActorId(id);
    assert(actor.0@ =~= hactor(change.hash));
    match actors.insert(actor) {
        ActorInsert::Existing(index) => { index }
        ActorInsert::Inserted(shift) => {
            graph.insert_actor(shift);
            proof {
                let t = actors.table@; let g = *graph; let p = shift as int;
                assert forall|a: int| 0 <= a < t0.len() implies t[sh(a, p)] == #[trigger] t0[a] by { }
                assert(t[p].0@ == hactor(change.hash));
                assert forall|a: Seq<u8>| #[trigger] has_actor(t0, a) implies has_actor(t, a) by { let i = choose|i: int| 0 <= i < t0.len() && (#[trigger] t0[i]).0@ == a; assert(t[sh(i, p)].0@ == a); }
                assert forall|a: int, b: int| 0 <= a < t.len() && 0 <= b < t.len() && (#[trigger] t[a]).0@ == (#[trigger] t[b]).0@ implies a == b by {
                    let a0 = if a > p { a - 1 } else { a }; let b0 = if b > p { b - 1 } else { b };
                    if a != p { assert(t[a] == t0[a0]); } if b != p { assert(t[b] == t0[b0]); }
                }
                assert forall|i: int| 0 <= i < g.hashes@.len() implies #[trigger] g.actors@[i] < t.len() && t[g.actors@[i] as int].0@ == hactor(g.hashes@[i]) by {
                    let a = g0.actors@[i] as int; assert(a < t0.len()); assert(g.actors@[i] == sh(a, p)); assert(t[sh(a, p)] == t0[a]);
                }
                assert forall|b: int| #![trigger t[b]] 0 <= b < t.len() && !used(g, b) implies t[b].0@ == hactor(change.hash) || exists|a: int| 0 <= a < t0.len() && !used(g0, a) && (#[trigger] t0[a]).0@ == t[b].0@ by {
                    if b != p { let a = if b > p { b - 1 } else { b }; assert(sh(a, p) == b); assert(g.seq_index@[sh(a, p)] == g0.seq_index@[a]); assert(t0[a] == t[b]); }
                }
            }
            shift
        }
    }
}

// =====================================================================================
// History
// =====================================================================================
// the change's actor is in the table and its number is that actor's next one, so the assertion in `add_change` holds
pub proof fn lemma_can_add(g: ChangeGraph, t: Seq<ActorId>, c: Change, a: int)
    requires g_inv(g), act_ok(t, g), change_ok(c), M::wf(gdeps(), N()), chain_ok(c.hash), has_deps(g, c), 0 <= a < t.len(), t[a].0@ == hactor(c.hash),
        forall|j: int| 0 <= j < g.hashes@.len() ==> !same_seq(c.hash, #[trigger] g.hashes@[j]),
    ensures can_add(g, c, a),
{
    let ix = g.seq_index@[a]@; let s = hseq(c.hash) as int;
    assert forall|i: int| 0 <= i < g.hashes@.len() implies (#[trigger] g.actors@[i] == a <==> hactor(g.hashes@[i]) == hactor(c.hash)) by { assert(t[g.actors@[i] as int].0@ == hactor(g.hashes@[i])); }
    if s <= ix.len() {
        let j = g.seq_index@[a]@[s - 1] as int;
        assert(g.actors@[j] == a && g.seq@[j] == s); assert(g.seq@[j] == hseq(g.hashes@[j])); assert(same_seq(c.hash, g.hashes@[j]));
    }
    if s > 1 {
        lemma_deps_in(g, c); lemma_prev_stored(g, c.hash);
        let i = choose|i: int| 0 <= i < g.hashes@.len() && #[trigger] hactor(g.hashes@[i]) == hactor(c.hash) && hseq(g.hashes@[i]) == hseq(c.hash) - 1 && M::closure(gdeps(), N(), vset(hdeps(c.hash))).contains(rank(g.hashes@[i]));
        assert(g.actors@[i] == a); assert(g.seq@[i] == hseq(g.hashes@[i]));
    }
}
proof fn lemma_deps_in(g: ChangeGraph, c: Change) requires change_ok(c), has_deps(g, c), ensures forall|d: ChangeHash| hdeps(c.hash).contains(d) ==> g.hashes@.contains(d), {
    assert forall|d: ChangeHash| hdeps(c.hash).contains(d) implies g.hashes@.contains(d) by { let k = choose|k: int| 0 <= k < c.dependencies@.len() && c.dependencies@[k] == d; assert(g.hashes@.contains(c.dependencies@[k])); }
}
// a change whose number is above 1 has its actor in the table
proof fn lemma_actor_known(g: ChangeGraph, t: Seq<ActorId>, c: Change)
    requires g_inv(g), act_ok(t, g), change_ok(c), M::wf(gdeps(), N()), chain_ok(c.hash), has_deps(g, c), hseq(c.hash) > 1, ensures has_actor(t, hactor(c.hash)),
{
    lemma_deps_in(g, c); lemma_prev_stored(g, c.hash);
    let i = choose|i: int| 0 <= i < g.hashes@.len() && #[trigger] hactor(g.hashes@[i]) == hactor(c.hash) && hseq(g.hashes@[i]) == hseq(c.hash) - 1 && M::closure(gdeps(), N(), vset(hdeps(c.hash))).contains(rank(g.hashes@[i]));
    assert(t[g.actors@[i] as int].0@ == hactor(c.hash));
}
pub open spec fn heads_ok(deps: Set<ChangeHash>, hs: Seq<ChangeHash>) -> bool { forall|h: ChangeHash| #[trigger] deps.contains(h) <==> is_head(hs, h) }

/// Record changes in a document's history without applying their operations.
pub(super) struct History<'a> {
    pub graph: &'a mut ChangeGraph,
    pub heads: &'a mut HashSet<ChangeHash>,
    pub actors: &'a ActorTable,
}
impl<'a> History<'a> {
    /// Record a change and report whether it resolves a pending boundary.
    ///
    /// The actor must exist and dependencies must already be in the graph.
    // CHANGE [P1]: the write-frontier boundary is part of visibility, so nothing is returned.
    pub(super) fn update(&mut self, change: &Change)
        requires g_inv(*old(self).graph), act_ok(old(self).actors.table@, *old(self).graph), heads_ok(old(self).heads@, old(self).graph.hashes@),
            change_ok(*change), n_ok(*old(self).graph, *change), !old(self).graph.hashes@.contains(change.hash), has_deps(*old(self).graph, *change),
            has_actor(old(self).actors.table@, hactor(change.hash)),
            forall|a: int| 0 <= a < old(self).actors.table@.len() && (#[trigger] old(self).actors.table@[a]).0@ == hactor(change.hash) ==> can_add(*old(self).graph, *change, a),
        ensures final(self).actors == old(self).actors, *final(final(self).graph) == *final(old(self).graph), *final(final(self).heads) == *final(old(self).heads),
            g_inv(*final(self).graph), act_ok(old(self).actors.table@, *final(self).graph), final(self).graph.hashes@ == old(self).graph.hashes@.push(change.hash),
            heads_ok(final(self).heads@, final(self).graph.hashes@),
            forall|a: int| #![trigger used(*final(self).graph, a)] 0 <= a < old(self).actors.table@.len() && !used(*final(self).graph, a) ==> !used(*old(self).graph, a) && old(self).actors.table@[a].0@ != hactor(change.hash),
    {
        let ghost g0 = *self.graph; let ghost t = self.actors.table@;
        self.update_heads(change);

        // CHANGE [P4]: `.expect(..)` -> match; the other case is proved impossible, here and below.
        let actor_index = match self
            .actors
            .lookup(change.actor_id()) { Some(i) => i, None => { assert(false); 0 } };

        match self
            .graph
            .add_change(change, actor_index) { Ok(_) => {}, Err(_) => { proof { assert(false); } } }
        proof {
            let g = *self.graph;
            lemma_deps_in(g0, *change);
            assert forall|h: ChangeHash| #[trigger] self.heads@.contains(h) <==> is_head(g.hashes@, h) by { lemma_head_push(g0, change.hash, h); }
            assert forall|i: int| 0 <= i < g.hashes@.len() implies #[trigger] g.actors@[i] < t.len() && t[g.actors@[i] as int].0@ == hactor(g.hashes@[i]) by { if i < g0.hashes@.len() { assert(g0.actors@[i] < t.len()); } }
            assert forall|a: int| #![trigger used(g, a)] 0 <= a < t.len() && !used(g, a) implies !used(g0, a) && t[a].0@ != hactor(change.hash) by { if a != actor_index { assert(g.seq_index@[a] == g0.seq_index@[a]); } }
        }
    }

    fn update_heads(&mut self, change: &Change)
        requires change_ok(*change),
        ensures final(self).actors == old(self).actors, *final(self).graph == *old(self).graph, *final(final(self).graph) == *final(old(self).graph), *final(final(self).heads) == *final(old(self).heads),
            forall|h: ChangeHash| #[trigger] final(self).heads@.contains(h) <==> h == change.hash || (old(self).heads@.contains(h) && !hdeps(change.hash).contains(h)),
    {
        let deps = change.deps(); let ghost hs0 = self.heads@;
        // CHANGE [Q3]: iterator `for` loop -> while loop.
        let mut i = 0;
        while i < deps.len()
            invariant 0 <= i <= deps@.len(), self.actors == old(self).actors, *self.graph == *old(self).graph, *final(self.graph) == *final(old(self).graph), *final(self.heads) == *final(old(self).heads),
                forall|h: ChangeHash| #[trigger] self.heads@.contains(h) <==> hs0.contains(h) && forall|k: int| 0 <= k < i ==> #[trigger] deps@[k] != h,
            decreases deps@.len() - i
        {
            let dependency = &deps[i];
            self.heads.remove(dependency);
            i += 1;
        }
        self.heads.insert(change.hash());
    }
}

// =====================================================================================
// Applying the ready changes
// =====================================================================================
pub open spec fn ohash(cs: Seq<Change>, o: Seq<usize>) -> Seq<ChangeHash> { Seq::new(o.len(), |p: int| chash(cs[o[p] as int])) }
// facts that do not change while the changes `cs` are applied in order `o` to a document that started with `hs`
#[verifier::opaque]
pub open spec fn job(hs: Seq<ChangeHash>, cs: Seq<Change>, o: Seq<usize>) -> bool {
    &&& M::wf(gdeps(), N()) && chgs_ok(cs) && distinct(cs) && seqs_distinct(cs) && seqs_new(cs, hs) && ordered_ok(cs, vset(hs), o)
    &&& forall|i: int| 0 <= i < cs.len() ==> !hs.contains(chash(#[trigger] cs[i])) && chain_ok(chash(cs[i]))
    &&& cap(vset(hs).union(chgs_set(cs)))
}
// after the first `p` of them
#[verifier::opaque]
pub open spec fn upto(hs: Seq<ChangeHash>, cs: Seq<Change>, o: Seq<usize>, p: int, g: ChangeGraph, t: Seq<ActorId>, deps: Set<ChangeHash>) -> bool {
    &&& g_inv(g) && act_ok(t, g) && heads_ok(deps, g.hashes@) && g.hashes@ == hs + ohash(cs, o.take(p))
    // the actors of the first changes still to come are in the table, and only they may have no change yet
    &&& forall|q: int| p <= q < o.len() && hseq(chash(cs[#[trigger] o[q] as int])) == 1 ==> has_actor(t, hactor(chash(cs[o[q] as int])))
    &&& forall|a: int| #![trigger used(g, a)] 0 <= a < t.len() && !used(g, a) ==> exists|q: int| p <= q < o.len() && t[a].0@ == hactor(chash(cs[#[trigger] o[q] as int])) && hseq(chash(cs[o[q] as int])) == 1
}
// while the actors of the new first changes are inserted
#[verifier::opaque]
pub open spec fn acts(cs: Seq<Change>, o: Seq<usize>, p: int, g: ChangeGraph, t: Seq<ActorId>) -> bool {
    &&& g_inv(g) && act_ok(t, g)
    &&& forall|q: int| 0 <= q < p && hseq(chash(cs[#[trigger] o[q] as int])) == 1 ==> has_actor(t, hactor(chash(cs[o[q] as int])))
    &&& forall|a: int| #![trigger used(g, a)] 0 <= a < t.len() && !used(g, a) ==> exists|q: int| 0 <= q < p && t[a].0@ == hactor(chash(cs[#[trigger] o[q] as int])) && hseq(chash(cs[o[q] as int])) == 1
}
proof fn lemma_acts_step(cs: Seq<Change>, o: Seq<usize>, p: int, g: ChangeGraph, t: Seq<ActorId>, g2: ChangeGraph, t2: Seq<ActorId>)
    requires acts(cs, o, p, g, t), 0 <= p < o.len(),
        ({ let c = cs[o[p] as int]; if hseq(chash(c)) != 1 { g2 == g && t2 == t } else {
            g_inv(g2) && act_ok(t2, g2) && has_actor(t2, hactor(chash(c))) && (forall|a: Seq<u8>| #[trigger] has_actor(t, a) ==> has_actor(t2, a))
            && forall|b: int| #![trigger t2[b]] 0 <= b < t2.len() && !used(g2, b) ==> t2[b].0@ == hactor(chash(c)) || exists|a: int| 0 <= a < t.len() && !used(g, a) && (#[trigger] t[a]).0@ == t2[b].0@ } }),
    ensures acts(cs, o, p + 1, g2, t2),
{
    reveal(acts);
    assert forall|q: int| 0 <= q < p + 1 && hseq(chash(cs[#[trigger] o[q] as int])) == 1 implies has_actor(t2, hactor(chash(cs[o[q] as int]))) by { if q < p { assert(has_actor(t, hactor(chash(cs[o[q] as int])))); } }
    assert forall|b: int| #![trigger used(g2, b)] 0 <= b < t2.len() && !used(g2, b) implies exists|q: int| 0 <= q < p + 1 && t2[b].0@ == hactor(chash(cs[#[trigger] o[q] as int])) && hseq(chash(cs[o[q] as int])) == 1 by {
        let _ = t2[b];
        if hseq(chash(cs[o[p] as int])) == 1 && t2[b].0@ == hactor(chash(cs[o[p] as int])) { }
        else {
            let a = if hseq(chash(cs[o[p] as int])) == 1 { choose|a: int| 0 <= a < t.len() && !used(g, a) && (#[trigger] t[a]).0@ == t2[b].0@ } else { b };
            let q = choose|q: int| 0 <= q < p && t[a].0@ == hactor(chash(cs[#[trigger] o[q] as int])) && hseq(chash(cs[o[q] as int])) == 1;
            assert(t2[b].0@ == hactor(chash(cs[o[q] as int])));
        }
    }
}
// everything `History::update` requires for the change at position p
proof fn lemma_upto_ready(hs: Seq<ChangeHash>, cs: Seq<Change>, o: Seq<usize>, p: int, g: ChangeGraph, t: Seq<ActorId>, deps: Set<ChangeHash>)
    requires job(hs, cs, o), upto(hs, cs, o, p, g, t, deps), 0 <= p < o.len(),
    ensures o[p] < cs.len(), ({ let c = cs[o[p] as int];
        g_inv(g) && act_ok(t, g) && heads_ok(deps, g.hashes@) && change_ok(c) && n_ok(g, c) && !g.hashes@.contains(c.hash) && has_deps(g, c) && has_actor(t, hactor(c.hash))
        && forall|a: int| 0 <= a < t.len() && (#[trigger] t[a]).0@ == hactor(c.hash) ==> can_add(g, c, a) }),
{
    reveal(job); reveal(upto);
    let ot = o.take(p); let oh = ohash(cs, ot); let c = cs[o[p] as int]; let gh = g.hashes@;
    assert(o[p] < cs.len());
    assert forall|j: int| 0 <= j < gh.len() implies #[trigger] gh[j] != c.hash && !same_seq(c.hash, gh[j]) by {
        if j < hs.len() { assert(gh[j] == hs[j]); assert(hs.contains(hs[j])); assert(!same_seq(chash(cs[o[p] as int]), hs[j])); }
        else { let q = j - hs.len(); assert(gh[j] == oh[q]); assert(ot[q] == o[q]); assert(o[q] < cs.len()); assert(oh[q] == chash(cs[o[q] as int])); }
    }
    assert forall|k: int| 0 <= k < c.dependencies@.len() implies gh.contains(#[trigger] c.dependencies@[k]) by {
        let d = c.dependencies@[k]; assert(cdeps(cs, o[p] as int).contains(d));
        if vset(hs).contains(rank(d)) { let j = choose|j: int| 0 <= j < hs.len() && hs[j] == d; assert(gh[j] == d); }
        else { assert(emitted(cs, ot).contains(d)); let q = choose|q: int| 0 <= q < ot.len() && #[trigger] ot[q] < cs.len() && chash(cs[ot[q] as int]) == d; assert(gh[hs.len() + q] == oh[q]); }
    }
    let s = vset(hs).union(chgs_set(cs));
    assert(cg_doc(g).subset_of(s)) by {
        assert forall|x: int| cg_doc(g).contains(x) implies s.contains(x) by {
            let j = choose|j: int| 0 <= j < gh.len() && rank(#[trigger] gh[j]) == x;
            if j < hs.len() { assert(rank(hs[j]) == x); } else { let q = j - hs.len(); assert(ot[q] == o[q]); assert(o[q] < cs.len()); assert(gh[j] == oh[q]); assert(rank(chash(cs[o[q] as int])) == x); }
        }
    }
    assert(s.contains(rank(c.hash))) by { assert(rank(chash(cs[o[p] as int])) == rank(c.hash)); }
    lemma_cap(g, c, s);
    assert(chain_ok(c.hash)) by { assert(chain_ok(chash(cs[o[p] as int]))); }
    if hseq(c.hash) > 1 { lemma_actor_known(g, t, c); }
    assert forall|a: int| 0 <= a < t.len() && (#[trigger] t[a]).0@ == hactor(c.hash) implies can_add(g, c, a) by { lemma_can_add(g, t, c, a); }
}
proof fn lemma_upto_step(hs: Seq<ChangeHash>, cs: Seq<Change>, o: Seq<usize>, p: int, g: ChangeGraph, t: Seq<ActorId>, deps: Set<ChangeHash>, g2: ChangeGraph, deps2: Set<ChangeHash>)
    requires upto(hs, cs, o, p, g, t, deps), 0 <= p < o.len(), g_inv(g2), act_ok(t, g2), heads_ok(deps2, g2.hashes@), g2.hashes@ == g.hashes@.push(chash(cs[o[p] as int])),
        forall|a: int| #![trigger used(g2, a)] 0 <= a < t.len() && !used(g2, a) ==> !used(g, a) && t[a].0@ != hactor(chash(cs[o[p] as int])),
    ensures upto(hs, cs, o, p + 1, g2, t, deps2),
{
    reveal(upto);
    assert(hs + ohash(cs, o.take(p + 1)) =~= (hs + ohash(cs, o.take(p))).push(chash(cs[o[p] as int])));
    assert forall|a: int| #![trigger used(g2, a)] 0 <= a < t.len() && !used(g2, a) implies exists|q: int| p + 1 <= q < o.len() && t[a].0@ == hactor(chash(cs[#[trigger] o[q] as int])) && hseq(chash(cs[o[q] as int])) == 1 by {
        let q = choose|q: int| p <= q < o.len() && t[a].0@ == hactor(chash(cs[#[trigger] o[q] as int])) && hseq(chash(cs[o[q] as int])) == 1; assert(q != p);
    }
}
// what applying the ready changes achieves, in the model's terms
proof fn lemma_applied(hs: Seq<ChangeHash>, cs: Seq<Change>, o: Seq<usize>, a: Automerge, q2: Seq<Change>)
    requires job(hs, cs, o), maximal(cs, vset(hs), o), upto(hs, cs, o, o.len() as int, a.change_graph, a.actors.table@, a.deps@), staged_ok(a.staged), chained(vset(hs)), chained(chgs_set(cs)),
        cs.len() <= usize::MAX, q2 == a.staged.changes@, forall|h: ChangeHash| #[trigger] has_hash(q2, h) <==> has_hash(cs, h) && !emitted(cs, o).contains(h),
    ensures M::drain_ok(gdeps(), vset(hs), chgs_set(cs), a_doc(a)), a_queue(a) == chgs_set(cs).difference(a_doc(a)), a_wf(a),
{
    reveal(job); reveal(upto); reveal(a_fields); reveal(chained);
    let g = a.change_graph; let gh = g.hashes@; let n = o.len() as int; let doc = a_doc(a); let pool = chgs_set(cs); let q = a_queue(a);
    assert(o.take(n) =~= o); let oh = ohash(cs, o);
    lemma_g_closed(g);
    assert forall|h: ChangeHash| #[trigger] doc.contains(rank(h)) <==> hs.contains(h) || emitted(cs, o).contains(h) by {
        if doc.contains(rank(h)) { assert(gh.contains(h)); let j = choose|j: int| 0 <= j < gh.len() && gh[j] == h; if j < hs.len() { assert(hs[j] == h); } else { let p = j - hs.len(); assert(oh[p] == h); assert(o[p] < cs.len()); assert(chash(cs[o[p] as int]) == h); } }
        if hs.contains(h) { let j = choose|j: int| 0 <= j < hs.len() && hs[j] == h; assert(gh[j] == h); }
        if emitted(cs, o).contains(h) { let p = choose|p: int| 0 <= p < o.len() && #[trigger] o[p] < cs.len() && chash(cs[o[p] as int]) == h; assert(gh[hs.len() + p] == oh[p]); assert(oh[p] == h); }
    }
    assert forall|x: int| vset(hs).contains(x) implies doc.contains(x) by { let j = choose|j: int| 0 <= j < hs.len() && rank(#[trigger] hs[j]) == x; assert(hs.contains(hs[j])); assert(doc.contains(rank(hs[j]))); }
    assert forall|x: int| doc.contains(x) implies vset(hs).union(pool).contains(x) by {
        let j = choose|j: int| 0 <= j < gh.len() && rank(#[trigger] gh[j]) == x; let h = gh[j]; assert(doc.contains(rank(h)));
        if !hs.contains(h) { let p = choose|p: int| 0 <= p < o.len() && #[trigger] o[p] < cs.len() && chash(cs[o[p] as int]) == h; assert(rank(chash(cs[o[p] as int])) == x); }
    }
    assert forall|i: int| 0 <= i < cs.len() implies (doc.contains(rank(chash(#[trigger] cs[i]))) <==> emitted(cs, o).contains(chash(cs[i]))) by { assert(!hs.contains(chash(cs[i]))); }
    assert forall|c: int| pool.contains(c) && !doc.contains(c) implies !(gdeps()(c).subset_of(doc)) by {
        let i = choose|i: int| 0 <= i < cs.len() && rank(chash(#[trigger] cs[i])) == c;
        assert(!o.contains(i as usize)) by { if o.contains(i as usize) { let p = choose|p: int| 0 <= p < o.len() && o[p] == i as usize; assert(o[p] < cs.len() && chash(cs[o[p] as int]) == chash(cs[i])); assert(emitted(cs, o).contains(chash(cs[i]))); } }
        let h = choose|h: ChangeHash| #[trigger] cdeps(cs, i).contains(h) && blocking(cs, vset(hs), o).contains(h);
        assert(!hs.contains(h)); assert(!doc.contains(rank(h))); assert(gdeps()(c).contains(rank(h)));
    }
    assert forall|x: int| q.contains(x) <==> pool.contains(x) && !doc.contains(x) by {
        if q.contains(x) { let i = choose|i: int| 0 <= i < q2.len() && rank(chash(#[trigger] q2[i])) == x; let h = chash(q2[i]); assert(has_hash(q2, h)); lemma_chgs_has(cs, h); let j = choose|j: int| 0 <= j < cs.len() && chash(#[trigger] cs[j]) == h; assert(doc.contains(rank(chash(cs[j]))) <==> emitted(cs, o).contains(h)); }
        if pool.contains(x) && !doc.contains(x) { let j = choose|j: int| 0 <= j < cs.len() && rank(chash(#[trigger] cs[j])) == x; let h = chash(cs[j]); assert(has_hash(cs, h)); assert(has_hash(q2, h)); lemma_chgs_has(q2, h); }
    }
    assert(q =~= pool.difference(doc));
    assert(q.intersect(doc) =~= ISet::<int>::empty());
    assert forall|i: int, j: int| 0 <= i < q2.len() && 0 <= j < gh.len() implies !same_seq(chash(#[trigger] q2[i]), #[trigger] gh[j]) by {
        let h = chash(q2[i]); assert(has_hash(q2, h)); let k = choose|k: int| 0 <= k < cs.len() && chash(#[trigger] cs[k]) == h;
        if j < hs.len() { assert(gh[j] == hs[j]); assert(!same_seq(chash(cs[k]), hs[j])); }
        else { let p = j - hs.len(); assert(gh[j] == oh[p]); assert(o[p] < cs.len()); assert(oh[p] == chash(cs[o[p] as int])); if same_seq(h, gh[j]) { assert(k == o[p]); assert(emitted(cs, o).contains(h)); } }
    }
    assert(chained(doc)) by { assert forall|h: ChangeHash| #[trigger] doc.contains(rank(h)) implies chain_ok(h) by { assert(vset(hs).union(pool).contains(rank(h))); } }
    assert(chained(q)) by { assert forall|h: ChangeHash| #[trigger] q.contains(rank(h)) implies chain_ok(h) by { assert(pool.contains(rank(h))); } }
    assert(a_fields(a)) by {
        assert forall|i: int| 0 <= i < a.actors.table@.len() implies #[trigger] used(g, i) by { if !used(g, i) { let t = a.actors.table@; assert(t[i].0@ == t[i].0@); } }
    }
}
// queue and document fit together, and the capacity suffices; the queue may hold changes that are ready
pub open spec fn loose(a: Automerge) -> bool {
    &&& M::wf(gdeps(), N()) && a_fields(a) && chained(a_doc(a)) && chained(a_queue(a)) && cap(a_doc(a).union(a_queue(a)))
    &&& forall|i: int| 0 <= i < a.staged.changes@.len() ==> !a_doc(a).contains(rank(chash(#[trigger] a.staged.changes@[i])))
}
proof fn lemma_job(a: Automerge, o: Seq<usize>) requires loose(a), ordered_ok(a.staged.changes@, a_doc(a), o),
    ensures job(a.change_graph.hashes@, a.staged.changes@, o), acts(a.staged.changes@, o, 0, a.change_graph, a.actors.table@),
{
    reveal(a_fields); reveal(job); reveal(acts); reveal(chained);
    let cs = a.staged.changes@; let hs = a.change_graph.hashes@;
    assert forall|i: int| 0 <= i < cs.len() implies !hs.contains(chash(#[trigger] cs[i])) && chain_ok(chash(cs[i])) by { assert(!a_doc(a).contains(rank(chash(cs[i])))); assert(a_queue(a).contains(rank(chash(cs[i])))); }
}
proof fn lemma_acts_done(hs: Seq<ChangeHash>, cs: Seq<Change>, o: Seq<usize>, g: ChangeGraph, t: Seq<ActorId>, deps: Set<ChangeHash>)
    requires acts(cs, o, o.len() as int, g, t), heads_ok(deps, hs), g.hashes@ == hs, ensures upto(hs, cs, o, 0, g, t, deps),
{ reveal(acts); reveal(upto); assert(hs + ohash(cs, o.take(0)) =~= hs); }

// TRUSTED [X1]: whether the patch log accepts the document or a new event (PatchLog::validate, transition_to,
// BatchApply::walk_and_record). Trusted: it does not panic, and a log that was made by `PatchLog::inactive()` and used with
// one document only is never refused. The original refuses a log only if it lists an actor that the document does not have:
// a new log lists none, and it then takes over the list of the document. About other logs any answer is allowed for.
#[verifier::external_body]
fn log_accepts(log: &mut PatchLog) -> (r: bool) ensures old(log).own ==> r && final(log).own, { unimplemented!() }
// A name for the changes that the author rules can forbid in this document: an author where the actor already has one, or in
// a change that is not the actor's first. Nothing else is known about it.
pub uninterp spec fn author_bad(doc: Automerge, change: Change) -> bool;
// TRUSTED [X2]: whether the change breaks a rule about authors; true only for changes that `author_bad` names.
#[verifier::external_body]
fn author_error(doc: &Automerge, change: &Change) -> (r: bool) ensures r ==> author_bad(*doc, *change), { unimplemented!() }
// A name for the bytes that `load_with_options` refuses. Nothing else is known about it.
pub uninterp spec fn load_bad(data: Seq<u8>) -> bool;

proof fn lemma_clash(u: ISet<int>, x: ChangeHash, y: ChangeHash)
    requires x != y, u.contains(rank(x)), u.contains(rank(y)), same_seq(x, y), ensures clash(u), { reveal(clash); }
// more changes, more reasons
proof fn lemma_bad_more(a: Automerge, l: ISet<int>, b: ISet<int>) requires bad_changes(a, l), l.subset_of(b), ensures bad_changes(a, b), {
    let s = a_doc(a).union(a_queue(a));
    if clash(s.union(l)) {
        reveal(clash);
        let (x, y) = choose|x: ChangeHash, y: ChangeHash| x != y && #[trigger] s.union(l).contains(rank(x)) && #[trigger] s.union(l).contains(rank(y)) && same_seq(x, y);
        assert(s.union(b).contains(rank(x)) && s.union(b).contains(rank(y)));
    } else {
        reveal(bad_author);
        let c = choose|c: Change| #[trigger] author_bad(a, c) && l.contains(rank(chash(c)));
        assert(b.contains(rank(chash(c))));
    }
}
// a queued or new change with the actor and number of the new change `c`
proof fn lemma_taken(v: Seq<Change>, u: ISet<int>, c: Change)
    requires has_seq(v, chash(c)), !has_hash(v, chash(c)), chgs_set(v).subset_of(u), u.contains(rank(chash(c))), ensures clash(u),
{
    let i = choose|i: int| 0 <= i < v.len() && same_seq(chash(#[trigger] v[i]), chash(c));
    assert(chash(v[i]) != chash(c)); assert(chgs_set(v).contains(rank(chash(v[i]))));
    lemma_clash(u, chash(v[i]), chash(c));
}

// one of the changes `hs` is number s of this actor
pub open spec fn has_num(hs: Seq<ChangeHash>, actor: Seq<u8>, s: int) -> bool { exists|j: int| 0 <= j < hs.len() && hactor(#[trigger] hs[j]) == actor && hseq(hs[j]) == s }

impl Automerge {
    fn seq_for_actor(&self, actor: &ActorId) -> (r: u64)
        requires a_fields(*self),
        // no stored change of this actor has a larger number
        ensures forall|j: int| 0 <= j < self.change_graph.hashes@.len() && hactor(#[trigger] self.change_graph.hashes@[j]) == actor.0@ ==> hseq(self.change_graph.hashes@[j]) <= r,
            // and every number up to r belongs to one
            forall|s: int| 1 <= s <= r ==> #[trigger] has_num(self.change_graph.hashes@, actor.0@, s),
    {
        proof { reveal(a_fields); }
        // CHANGE [P4]: map/unwrap_or -> match.
        let r = match self
            .actors
            .lookup(actor) { Some(idx) => self.change_graph.seq_for_actor(idx), None => 0 };
        proof {
            let g = self.change_graph; let t = self.actors.table@;
            assert forall|j: int| 0 <= j < g.hashes@.len() && hactor(#[trigger] g.hashes@[j]) == actor.0@ implies hseq(g.hashes@[j]) <= r by {
                let a = g.actors@[j] as int; assert(t[a].0@ == actor.0@); assert(g.seq@[j] == hseq(g.hashes@[j])); assert(g.seq@[j] <= g.seq_index@[a]@.len());
            }
            assert forall|s: int| 1 <= s <= r implies #[trigger] has_num(g.hashes@, actor.0@, s) by {
                let a = choose|a: int| 0 <= a < t.len() && (#[trigger] t[a]).0@ == actor.0@ && r == g.seq_index@[a]@.len();
                let j = g.seq_index@[a]@[s - 1] as int;
                assert(g.actors@[j] == a && g.seq@[j] == s); assert(hseq(g.hashes@[j]) == s); assert(hactor(g.hashes@[j]) == actor.0@);
            }
        }
        r
    }

    pub(crate) fn has_actor_seq(&self, change: &Change) -> (r: bool)
        requires a_fields(*self), change_ok(*change),
        ensures !r ==> forall|j: int| 0 <= j < self.change_graph.hashes@.len() ==> !same_seq(chash(*change), #[trigger] self.change_graph.hashes@[j]),
            r && hseq(chash(*change)) >= 1 ==> has_num(self.change_graph.hashes@, hactor(chash(*change)), hseq(chash(*change)) as int),
    {
        self.seq_for_actor(change.actor_id()) >= change.seq()
    }

    pub fn apply_changes_log_patches(&mut self, changes: Vec<Change>, patch_log: &mut PatchLog) -> (r: Result<(), AutomergeError>)
        requires a_wf(*old(self)), chgs_ok(changes@), chained(chgs_set(changes@)), cap(a_doc(*old(self)).union(a_queue(*old(self))).union(chgs_set(changes@))),
        ensures match r {
            Ok(_) => M::drain_ok(gdeps(), a_doc(*old(self)), a_queue(*old(self)).union(chgs_set(changes@)), a_doc(*final(self)))
                && a_queue(*final(self)) == a_queue(*old(self)).union(chgs_set(changes@)).difference(a_doc(*final(self))) && a_wf(*final(self)),
            Err(e) => (!(e is PatchLogMismatch) ==> doc_kept(*old(self), *final(self))) && (e is PatchLogMismatch ==> !old(patch_log).own) && (!old(patch_log).own || bad_changes(*old(self), chgs_set(changes@))),
        },
    {
        self.apply_changes_batch_log_patches(changes, patch_log)
    }

    // CHANGE [P5]: takes a Vec instead of any iterator over changes.
    pub fn apply_changes_batch_log_patches(
        &mut self,
        changes: Vec<Change>,
        log: &mut PatchLog,
    ) -> (r: Result<(), AutomergeError>)
        requires a_wf(*old(self)), chgs_ok(changes@), chained(chgs_set(changes@)), cap(a_doc(*old(self)).union(a_queue(*old(self))).union(chgs_set(changes@))),
        ensures match r {
            Ok(_) => M::drain_ok(gdeps(), a_doc(*old(self)), a_queue(*old(self)).union(chgs_set(changes@)), a_doc(*final(self)))
                && a_queue(*final(self)) == a_queue(*old(self)).union(chgs_set(changes@)).difference(a_doc(*final(self))) && a_wf(*final(self)),
            Err(e) => (!(e is PatchLogMismatch) ==> doc_kept(*old(self), *final(self))) && (e is PatchLogMismatch ==> !old(log).own) && (!old(log).own || bad_changes(*old(self), chgs_set(changes@))),
        },
    {
        let ghost a0 = *self; let ghost input = changes@; let ghost cs = self.staged.changes@; let ghost hs = self.change_graph.hashes@;
        // Validate the observer before staging or applying incoming changes.
        // A rejected log leaves existing staged history and recorded events
        // available for retry. Once validation passes, actor-table growth during
        // apply_ready preserves compatibility for later patch-log migrations.
        // CHANGE [P1]: `log_accepts` stands for the patch-log calls that can fail.
        if !log_accepts(log) { return Err(AutomergeError::PatchLogMismatch); }
        let ghost own = log.own; let ghost all = a_doc(a0).union(a_queue(a0)).union(chgs_set(input));
        proof { reveal(a_fields); }

        // CHANGE [Q1]: the map from actors to their queued numbers is replaced by `seq_taken`.
        let mut seen: HashSet<ChangeHash> = HashSet::new();
        let mut i: usize = 0;
        while i < self.staged.changes.len()
            invariant 0 <= i <= cs.len(), cs == self.staged.changes@, forall|h: ChangeHash| #[trigger] seen@.contains(h) <==> exists|k: int| 0 <= k < i && chash(#[trigger] cs[k]) == h,
            decreases cs.len() - i
        {
            let ghost s0 = seen@;
            seen.insert(self.staged.changes[i].hash());
            proof {
                assert forall|h: ChangeHash| #[trigger] seen@.contains(h) <==> exists|k: int| 0 <= k < i + 1 && chash(#[trigger] cs[k]) == h by {
                    if s0.contains(h) { let k = choose|k: int| 0 <= k < i && chash(#[trigger] cs[k]) == h; assert(chash(cs[k]) == h); }
                    if h == chash(cs[i as int]) { assert(chash(cs[i as int]) == h); }
                }
            }
            i += 1;
        }

        let mut incoming = ChangeBatch::new();
        // CHANGE [Q3]: `for change in changes` -> the changes are taken from the front one by one.
        let mut changes = changes; let ghost mut n: int = 0;
        #[verifier::loop_isolation(false)]
        while changes.len() > 0
            invariant 0 <= n <= input.len(), changes@ == input.skip(n), chgs_ok(input), chained(chgs_set(input)), all == a_doc(a0).union(a_queue(a0)).union(chgs_set(input)), *self == a0, a0 == *old(self), a_wf(a0), a_fields(a0), g_inv(a0.change_graph), staged_ok(a0.staged), cs == a0.staged.changes@, hs == a0.change_graph.hashes@, batch_ok(incoming),
                forall|h: ChangeHash| #[trigger] seen@.contains(h) <==> has_hash(cs, h) || has_hash(incoming.changes@, h),
                forall|h: ChangeHash| #[trigger] has_hash(incoming.changes@, h) ==> has_hash(input, h) && !hs.contains(h),
                forall|k: int| 0 <= k < n ==> hs.contains(chash(#[trigger] input[k])) || seen@.contains(chash(input[k])),
                forall|k: int| 0 <= k < incoming.changes@.len() ==> !has_hash(cs, chash(#[trigger] incoming.changes@[k])) && !has_seq(cs, chash(incoming.changes@[k])),
                seqs_new(incoming.changes@, hs),
            decreases changes@.len()
        {
            let change = changes.remove(0);
            proof { assert(change == input[n]); assert(change_ok(input[n])); assert(changes@ =~= input.skip(n + 1)); assert(has_hash(input, chash(input[n]))); }
            let hash = change.hash();
            let ghost seen0 = seen@; let ghost in0 = incoming.changes@;
            if self.change_graph.has_change(&hash) || seen.contains(&hash) {
                proof { n = n + 1; }
                continue;
            }
            proof {
                assert(!hs.contains(hash) && !has_hash(cs, hash) && !has_hash(in0, hash)); lemma_chgs_has(input, hash); assert(all.contains(rank(hash)));
                assert(chain_ok(hash)) by { reveal(chained); }
            }
            if self.has_actor_seq(&change) {
                proof {
                    let j = choose|j: int| 0 <= j < hs.len() && hactor(#[trigger] hs[j]) == hactor(hash) && hseq(hs[j]) == hseq(hash);
                    assert(hs.contains(hs[j])); assert(a_doc(a0).contains(rank(hs[j]))); lemma_clash(all, hs[j], hash);
                }
                self.staged
                    .remove_actor_branch_from(change.actor_id(), change.seq().saturating_add(1));
                proof { lemma_fewer(a0, *self); }
                // CHANGE [P6]: the error does not say which change it was, here and below.
                return Err(AutomergeError::DuplicateSeqNumber);
            }
            // CHANGE [Q1].
            if seq_taken(&self.staged.changes, &change) || seq_taken(&incoming.changes, &change) {
                proof {
                    lemma_kept(a0);
                    if has_seq(cs, hash) { lemma_taken(cs, all, change); } else {
                        assert forall|x: int| chgs_set(in0).contains(x) implies all.contains(x) by { let i = choose|i: int| 0 <= i < in0.len() && rank(chash(#[trigger] in0[i])) == x; assert(has_hash(in0, chash(in0[i]))); lemma_chgs_has(input, chash(in0[i])); }
                        lemma_taken(in0, all, change);
                    }
                }
                return Err(AutomergeError::DuplicateSeqNumber);
            }
            // CHANGE [P1]: the two author checks.
            if author_error(&*self, &change) {
                proof { lemma_kept(a0); assert(author_bad(a0, change)); assert(bad_author(a0, chgs_set(input))) by { reveal(bad_author); } }
                return Err(AutomergeError::Author);
            }

            seen.insert(hash);
            // CHANGE [P4]: `?` -> match; the error is proved impossible.
            match incoming.push(change) { Ok(_) => {}, Err(e) => { proof { assert(false); } return Err(e); } }
            proof {
                let v = incoming.changes@; assert(v == in0.push(change));
                assert forall|h: ChangeHash| #[trigger] has_hash(v, h) <==> has_hash(in0, h) || h == hash by { lemma_hash_push(in0, change, h); }
                assert forall|h: ChangeHash| #[trigger] seen@.contains(h) <==> has_hash(cs, h) || has_hash(v, h) by { assert(seen0.contains(h) <==> has_hash(cs, h) || has_hash(in0, h)); }
                assert forall|k: int| 0 <= k < n + 1 implies hs.contains(chash(#[trigger] input[k])) || seen@.contains(chash(input[k])) by { if k < n { assert(hs.contains(chash(input[k])) || seen0.contains(chash(input[k]))); } }
                assert forall|k: int| 0 <= k < v.len() implies !has_hash(cs, chash(#[trigger] v[k])) && !has_seq(cs, chash(v[k])) by { if k < in0.len() { assert(v[k] == in0[k]); } else { assert(!seen0.contains(hash)); } }
                assert forall|k: int, j: int| 0 <= k < v.len() && 0 <= j < hs.len() implies !same_seq(chash(#[trigger] v[k]), #[trigger] hs[j]) by { if k < in0.len() { assert(v[k] == in0[k]); } }
                n = n + 1;
            }
        }

        let ghost inc = incoming.changes@;
        self.staged.extend(incoming);
        proof { lemma_extended(a0, input, inc, *self); }
        let ghost a1 = *self;
        // CHANGE [P4]: `?` -> match.
        match self.apply_ready(log) { Ok(_) => {}, Err(e) => return Err(e) }
        proof { lemma_pool(a_doc(a0), a_queue(a0), chgs_set(input), a_queue(a1), a_doc(*self)); assert(a_queue(*self) =~= a_queue(a0).union(chgs_set(input)).difference(a_doc(*self))); }
        Ok(())
    }

    fn apply_ready(&mut self, log: &mut PatchLog) -> (r: Result<(), AutomergeError>)
        requires loose(*old(self)),
        ensures match r {
            Ok(_) => M::drain_ok(gdeps(), a_doc(*old(self)), a_queue(*old(self)), a_doc(*final(self))) && a_queue(*final(self)) == a_queue(*old(self)).difference(a_doc(*final(self))) && a_wf(*final(self)),
            Err(e) => e is PatchLogMismatch && !old(log).own,
        },
    {
        let ghost a0 = *self; let ghost cs = self.staged.changes@; let ghost hs = self.change_graph.hashes@;
        proof { reveal(a_fields); }
        let prepared = self.staged.prepare(&self.change_graph);
        let ghost o = prepared.ordered@;
        assert(self.staged.changes.len() == cs.len());

        // Align the batch and log with the incoming doc, taking a snapshot of
        // the mask before the op set mutation.
        // CHANGE [P1]: `log_accepts` stands for the patch-log calls that can fail.
        if !log_accepts(log) { return Err(AutomergeError::PatchLogMismatch); }

        // CHANGE [Q2]: positions in `staged.changes`. CHANGE [P1]: no BatchApply, so its list of changes is used directly.
        let changes: &[usize] = prepared.changes();
        proof { lemma_job(a0, o); }
        // Insert every new actor first: a later insertion would shift the
        // indices collected for the earlier ones. The second pass is pure
        // lookup. Registration is bulk: one visibility derivation per batch,
        // not one per new actor.
        // CHANGE [Q3]: iterator `for` loops -> while loops, here and below.
        let mut p: usize = 0;
        while p < changes.len()
            invariant 0 <= p <= o.len(), changes@ == o, self.staged == a0.staged, self.deps == a0.deps, cs == a0.staged.changes@, self.change_graph.hashes@ == hs, job(hs, cs, o), acts(cs, o, p as int, self.change_graph, self.actors.table@),
            decreases o.len() - p
        {
            let ghost g1 = self.change_graph; let ghost t1 = self.actors.table@;
            proof { reveal(job); reveal(acts); assert(o[p as int] < cs.len()); assert(change_ok(cs[o[p as int] as int])); }
            let change = &self.staged.changes[changes[p]];
            if change.seq() == 1 {
                insert_actor(&mut self.actors, &mut self.change_graph, change);
            }
            proof { lemma_acts_step(cs, o, p as int, g1, t1, self.change_graph, self.actors.table@); }
            p += 1;
        }

        proof { lemma_acts_done(hs, cs, o, self.change_graph, self.actors.table@, self.deps@); }
        let mut p: usize = 0;
        while p < changes.len()
            invariant 0 <= p <= o.len(), changes@ == o, self.staged == a0.staged, cs == a0.staged.changes@, job(hs, cs, o), upto(hs, cs, o, p as int, self.change_graph, self.actors.table@, self.deps@),
            decreases o.len() - p
        {
            let ghost g1 = self.change_graph; let ghost d1 = self.deps@; let ghost t1 = self.actors.table@;
            proof { lemma_upto_ready(hs, cs, o, p as int, g1, t1, d1); }
            let change = &self.staged.changes[changes[p]];
            // CHANGE [P1].
            let mut history = History { graph: &mut self.change_graph, heads: &mut self.deps, actors: &self.actors };
            history.update(change);
            proof { lemma_upto_step(hs, cs, o, p as int, g1, t1, d1, self.change_graph, self.deps@); }
            p += 1;
        }

        // CHANGE [P7]: ActorMaintenance::remove_unused is dropped: no actor is without changes here (lemma_applied proves it).
        // CHANGE [P1]: `log_accepts` stands for the patch-log calls that can fail.
        if !log_accepts(log) { return Err(AutomergeError::PatchLogMismatch); }

        // Remove completed entries only after operations and visibility are
        // consistent. Collecting hashes ends the borrowed batch's last use.
        let mut completed: HashSet<ChangeHash> = HashSet::new();
        let mut p: usize = 0;
        while p < changes.len()
            invariant 0 <= p <= o.len(), changes@ == o, self.staged == a0.staged, cs == a0.staged.changes@, forall|k: int| 0 <= k < o.len() ==> #[trigger] o[k] < cs.len(),
                forall|h: ChangeHash| #[trigger] completed@.contains(h) <==> emitted(cs, o.take(p as int)).contains(h),
            decreases o.len() - p
        {
            let ghost c0 = completed@;
            assert(o[p as int] < cs.len());
            completed.insert(self.staged.changes[changes[p]].hash());
            proof {
                let a = o.take(p as int); let b = o.take(p + 1);
                assert forall|h: ChangeHash| #[trigger] completed@.contains(h) <==> emitted(cs, b).contains(h) by {
                    if emitted(cs, a).contains(h) { let q = choose|q: int| 0 <= q < a.len() && #[trigger] a[q] < cs.len() && chash(cs[a[q] as int]) == h; assert(b[q] == a[q]); }
                    assert(b[p as int] == o[p as int]);
                    if emitted(cs, b).contains(h) { let q = choose|q: int| 0 <= q < b.len() && #[trigger] b[q] < cs.len() && chash(cs[b[q] as int]) == h; if q < p { assert(a[q] == b[q]); } }
                }
            }
            p += 1;
        }
        self.staged.remove_completed(&completed);
        proof { assert(o.take(o.len() as int) =~= o); lemma_applied(hs, cs, o, *self, self.staged.changes@); }
        Ok(())
    }
}
// a document that only lost queued changes
proof fn lemma_fewer(a0: Automerge, a: Automerge)
    requires a_wf(a0), a == (Automerge { staged: a.staged, ..a0 }), staged_ok(a.staged), forall|h: ChangeHash| #[trigger] has_hash(a.staged.changes@, h) ==> has_hash(a0.staged.changes@, h), ensures doc_kept(a0, a),
{
    reveal(a_fields); reveal(chained);
    let v = a.staged.changes@; let v0 = a0.staged.changes@;
    assert forall|x: int| a_queue(a).contains(x) implies a_queue(a0).contains(x) by { let i = choose|i: int| 0 <= i < v.len() && rank(chash(#[trigger] v[i])) == x; assert(has_hash(v, chash(v[i]))); lemma_chgs_has(v0, chash(v[i])); }
    assert(a_queue(a).intersect(a_doc(a)) =~= ISet::<int>::empty()) by { assert forall|x: int| !a_queue(a).intersect(a_doc(a)).contains(x) by { if a_queue(a).contains(x) && a_doc(a).contains(x) { assert(a_queue(a0).intersect(a_doc(a0)).contains(x)); } } }
    assert forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < a.change_graph.hashes@.len() implies !same_seq(chash(#[trigger] v[i]), #[trigger] a.change_graph.hashes@[j]) by {
        assert(has_hash(v, chash(v[i]))); let k = choose|k: int| 0 <= k < v0.len() && chash(#[trigger] v0[k]) == chash(v[i]); assert(!same_seq(chash(v0[k]), a0.change_graph.hashes@[j]));
    }
}
proof fn lemma_kept(a: Automerge) requires a_wf(a), ensures doc_kept(a, a), { }
// the queue extended with the new changes: old queue and input, without what is applied
proof fn lemma_extended(a0: Automerge, input: Seq<Change>, inc: Seq<Change>, a: Automerge)
    requires a_wf(a0), chained(chgs_set(input)), cap(a_doc(a0).union(a_queue(a0)).union(chgs_set(input))), a == (Automerge { staged: a.staged, ..a0 }), staged_ok(a.staged), a.staged.changes@ == a0.staged.changes@ + inc,
        forall|h: ChangeHash| #[trigger] has_hash(inc, h) ==> has_hash(input, h) && !a0.change_graph.hashes@.contains(h),
        forall|k: int| 0 <= k < input.len() ==> a0.change_graph.hashes@.contains(chash(#[trigger] input[k])) || has_hash(a0.staged.changes@, chash(input[k])) || has_hash(inc, chash(input[k])),
        seqs_new(inc, a0.change_graph.hashes@),
    ensures loose(a), a_queue(a) == a_queue(a0).union(chgs_set(input)).difference(a_doc(a0)),
{
    reveal(a_fields); reveal(chained);
    let v0 = a0.staged.changes@; let v = a.staged.changes@; let hs = a0.change_graph.hashes@; let n = v0.len() as int; let doc = a_doc(a0);
    assert forall|h: ChangeHash| #[trigger] has_hash(v, h) <==> has_hash(v0, h) || has_hash(inc, h) by {
        if has_hash(v0, h) { let i = choose|i: int| 0 <= i < v0.len() && chash(#[trigger] v0[i]) == h; assert(v[i] == v0[i]); }
        if has_hash(inc, h) { let i = choose|i: int| 0 <= i < inc.len() && chash(#[trigger] inc[i]) == h; assert(v[n + i] == inc[i]); }
        if has_hash(v, h) { let i = choose|i: int| 0 <= i < v.len() && chash(#[trigger] v[i]) == h; if i < n { assert(v0[i] == v[i]); } else { assert(inc[i - n] == v[i]); } }
    }
    assert forall|i: int| 0 <= i < v.len() implies !doc.contains(rank(chash(#[trigger] v[i]))) by {
        let h = chash(v[i]);
        if i < n { assert(v0[i] == v[i]); assert(a_queue(a0).contains(rank(chash(v0[i])))); if doc.contains(rank(h)) { assert(a_queue(a0).intersect(doc).contains(rank(h))); } }
        else { assert(inc[i - n] == v[i]); assert(has_hash(inc, h)); }
    }
    let u = a_queue(a0).union(chgs_set(input)).difference(doc);
    assert forall|x: int| a_queue(a).contains(x) <==> u.contains(x) by {
        if a_queue(a).contains(x) { let i = choose|i: int| 0 <= i < v.len() && rank(chash(#[trigger] v[i])) == x; let h = chash(v[i]); assert(has_hash(v, h)); lemma_chgs_has(v0, h); lemma_chgs_has(input, h); }
        if u.contains(x) {
            if a_queue(a0).contains(x) { let i = choose|i: int| 0 <= i < v0.len() && rank(chash(#[trigger] v0[i])) == x; let h = chash(v0[i]); assert(has_hash(v0, h)); assert(has_hash(v, h)); lemma_chgs_has(v, h); }
            else { let i = choose|i: int| 0 <= i < input.len() && rank(chash(#[trigger] input[i])) == x; let h = chash(input[i]); assert(!hs.contains(h)); assert(has_hash(v, h)); lemma_chgs_has(v, h); }
        }
    }
    assert(a_queue(a) =~= u);
    assert forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < hs.len() implies !same_seq(chash(#[trigger] v[i]), #[trigger] hs[j]) by { if i < n { assert(v0[i] == v[i]); } else { assert(inc[i - n] == v[i]); } }
    lemma_cap_sub(a_doc(a).union(a_queue(a)), a_doc(a0).union(a_queue(a0)).union(chgs_set(input)));
}
// the changes left out of the pool are already applied, so they make no difference
proof fn lemma_pool(s: ISet<int>, q: ISet<int>, m: ISet<int>, pool: ISet<int>, s2: ISet<int>)
    requires pool == q.union(m).difference(s), M::drain_ok(gdeps(), s, pool, s2), ensures M::drain_ok(gdeps(), s, q.union(m), s2), pool.difference(s2) == q.union(m).difference(s2),
{ assert(pool.difference(s2) =~= q.union(m).difference(s2)); }

// =====================================================================================
// load_incremental
// =====================================================================================
pub enum LoadedChanges { Complete(Vec<Change>), Partial { loaded: Vec<Change> } }
pub open spec fn loaded_of(l: LoadedChanges) -> Seq<Change> { match l { LoadedChanges::Complete(c) => c@, LoadedChanges::Partial { loaded } => loaded@ } }
// TRUSTED [X3]: parsing (storage/load.rs load_changes). From a sequence of valid chunks it returns valid changes, all of them
// among the encoded ones, and it leaves out only changes that are already applied (it skips a whole-document chunk if the
// document already has all heads of that chunk). About other byte strings only: the returned changes are valid.
#[verifier::external_body]
fn load_changes(data: &[u8], current: &ChangeGraph) -> (r: LoadedChanges)
    requires g_inv(*current),
    ensures chgs_ok(loaded_of(r)), whole(data@) ==> chgs_set(loaded_of(r)).subset_of(bytes_set(data@)) && bytes_set(data@).subset_of(chgs_set(loaded_of(r)).union(cg_doc(*current))),
{ unimplemented!() }

impl Automerge {
    fn is_empty(&self) -> (r: bool)
        requires a_wf(*self),
        ensures r ==> a_doc(*self) == ISet::<int>::empty() && a_queue(*self) == ISet::<int>::empty(),
    {
        proof { reveal(a_fields); if self.change_graph.hashes@.len() == 0 { assert(a_doc(*self) =~= ISet::<int>::empty()); } if self.staged.changes@.len() == 0 { assert(a_queue(*self) =~= ISet::<int>::empty()); } }
        self.change_graph.is_empty() && self.staged.is_empty()
    }
    // TRUSTED [X4], NOT COVERED: the first branch of load_incremental_log_patches. An empty document (nothing applied, nothing
    // queued) is replaced by the document that `load_with_options` builds from `data`. On an error nothing has changed, and
    // either `load_with_options` refused `data` (load_bad) or the document refused the patch log ([X1]).
    #[verifier::external_body]
    fn load_into_empty(&mut self, data: &[u8], patch_log: &mut PatchLog) -> (r: Result<usize, AutomergeError>)
        requires a_wf(*old(self)), a_doc(*old(self)) == ISet::<int>::empty(), a_queue(*old(self)) == ISet::<int>::empty(), whole(data@), chained(bytes_set(data@)), cap(bytes_set(data@)),
        ensures match r {
            Ok(_) => M::drain_ok(gdeps(), ISet::<int>::empty(), bytes_set(data@), a_doc(*final(self))) && a_queue(*final(self)) == bytes_set(data@).difference(a_doc(*final(self))) && a_wf(*final(self)),
            Err(e) => *final(self) == *old(self) && (e is PatchLogMismatch ==> !old(patch_log).own) && (!old(patch_log).own || load_bad(data@)),
        },
    { unimplemented!() }

    pub fn load_incremental_log_patches(
        &mut self,
        data: &[u8],
        patch_log: &mut PatchLog,
    ) -> (r: Result<usize, AutomergeError>)
        requires a_wf(*old(self)), whole(data@), chained(bytes_set(data@)), cap(a_doc(*old(self)).union(a_queue(*old(self))).union(bytes_set(data@))),
        ensures match r {
            // the applied changes are the largest set that the queue and the new changes allow, the rest is queued
            Ok(_) => M::drain_ok(gdeps(), a_doc(*old(self)), a_queue(*old(self)).union(bytes_set(data@)), a_doc(*final(self)))
                && a_queue(*final(self)) == a_queue(*old(self)).union(bytes_set(data@)).difference(a_doc(*final(self))) && a_wf(*final(self)),
            Err(e) => (!(e is PatchLogMismatch) ==> doc_kept(*old(self), *final(self))) && (e is PatchLogMismatch ==> !old(patch_log).own) && (!old(patch_log).own || may_refuse(*old(self), bytes_set(data@))),
        },
    {
        let ghost a0 = *self; let ghost b = bytes_set(data@);
        proof { lemma_a_graph(a0); }
        if self.is_empty() {
            // CHANGE [P8]: this branch is `load_into_empty`.
            proof { assert(a_doc(a0).union(a_queue(a0)).union(b) =~= b); assert(a_queue(a0).union(b) =~= b); }
            let r = self.load_into_empty(data, patch_log);
            proof { if load_bad(data@) { reveal(bad_load); } }
            return r;
        }
        // CHANGE [P1]: the text encoding and the mark-order check are not passed.
        let changes = match load_changes(
            data,
            &self.change_graph,
        ) {
            LoadedChanges::Complete(c) => c,
            LoadedChanges::Partial { loaded, .. } => {
                loaded
            }
        };
        let ghost l = chgs_set(changes@);
        proof {
            assert(chained(l)) by { reveal(chained); }
            let u = a_doc(a0).union(a_queue(a0)).union(b);
            assert(a_doc(a0).union(a_queue(a0)).union(l).subset_of(u));
            lemma_cap_sub(a_doc(a0).union(a_queue(a0)).union(l), u);
        }
        // CHANGE [P4]: `?` -> match. CHANGE [P1]: the count of new operations is not computed.
        match self.apply_changes_log_patches(changes, patch_log) { Ok(_) => {}, Err(e) => { proof { if bad_changes(a0, l) { lemma_bad_more(a0, l, b); } } return Err(e); } }
        proof {
            let q = a_queue(a0); let s = a_doc(a0); let s2 = a_doc(*self);
            assert(q.union(l).difference(s2) =~= q.union(b).difference(s2));
        }
        Ok(0)
    }
}
} // verus!
