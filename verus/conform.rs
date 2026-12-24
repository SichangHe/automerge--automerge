// Conformance of the real Automerge sync code (rust/automerge/src/sync.rs, sync/state.rs) to the protocol model
// (model.rs = proto_fix_live2.rs: Gen / Recv / Timeout steps).
//
// Layout: Part A trusted interface (external_body types and functions, each with a spec);
//         [trusted.py lists every trusted item of all files]
//         Part B code copied from the original with labelled changes ("CHANGE [Cn]" comments);
//         Part C abstraction function and conformance statements (as ensures of the copied functions).
// `verus/check_diff.py` diffs every copied function against the original source; the diff must equal
// `verus/expected_diff.txt`, so every change is visible.
use vstd::prelude::*;
use std::collections::{BTreeSet, HashSet};
use crate::model as M;
use crate::hash::*;
use vstd::std_specs::cmp::PartialEqSpec;
use crate::bloom::{BloomFilter, bloom_set, bloom_ok};
use crate::builder::*;
use crate::graph::{ChangeGraph, cap, cg_doc, cg_size, g_inv, is_head, lemma_linear};
use crate::staging::{StagedChanges, same_seq, seqs_new, staged_ok};
use crate::apply::{ActorTable, act_ok, author_bad, load_bad, used};

verus! {
broadcast use {group_hash, group_hlt, lemma_obeys_cmp, group_wf};

// =====================================================================================
// Part A: trusted interface
// =====================================================================================

// The hash type, its order, the numbering `rank` and the opaque `Change` are in hash.rs. BloomFilter is the copy in bloom.rs.

// ---- Have
pub struct Have { pub last_sync: Vec<ChangeHash>, pub bloom: BloomFilter }
impl Have {
    pub fn default() -> (r: Have)
        ensures r.last_sync@.len() == 0, bloom_set(r.bloom) == ISet::<int>::empty(), bloom_ok(r.bloom),
    { Have { last_sync: Vec::new(), bloom: BloomFilter::default() } }
}
pub open spec fn abs_have(h: Have) -> M::Have { M::Have { last_sync: vset(h.last_sync@), bloom: bloom_set(h.bloom) } }
pub open spec fn abs_haves(v: Seq<Have>) -> Seq<M::Have> { Seq::new(v.len(), |i: int| abs_have(v[i])) }

// ---- Change, ChunkList, PatchLog, errors
pub open spec fn chgs_ok(v: Seq<Change>) -> bool { forall|i: int| 0 <= i < v.len() ==> change_ok(#[trigger] v[i]) }
pub open spec fn chgs_set(v: Seq<Change>) -> ISet<int> { ISet::new(|x: int| exists|i: int| 0 <= i < v.len() && rank(chash(#[trigger] v[i])) == x) }

// ChunkList and MessageBuilder are copied and proved in builder.rs; `Change` is in hash.rs.

// CHANGE [Q7]: the patch log and the errors carry no data here. `own`: the log was made by `inactive()` and has been used
// with one document only. The real document never refuses such a log (TRUSTED [X1], apply.rs).
pub struct PatchLog { pub own: bool }
impl PatchLog {
    pub fn inactive() -> (r: PatchLog) ensures r.own, { PatchLog { own: true } }
}
#[derive(Debug)]
pub enum AutomergeError { DuplicateSeqNumber, Author, PatchLogMismatch, Load }

// ---- the document. CHANGE [C2]: Automerge is reduced to the fields the sync code uses: the change graph (graph.rs), the
// heads (`deps`), the changes waiting for their dependencies (`staged`, staging.rs) and the actor table (`ops.actors`,
// apply.rs). Operations are not modelled.
pub struct Automerge { pub change_graph: ChangeGraph, pub deps: HashSet<ChangeHash>, pub staged: StagedChanges, pub actors: ActorTable }
pub open spec fn a_doc(a: Automerge) -> ISet<int> { cg_doc(a.change_graph) }          // applied changes
pub open spec fn a_queue(a: Automerge) -> ISet<int> { chgs_set(a.staged.changes@) }   // queued changes
pub open spec fn a_deps(a: Automerge) -> M::Deps { gdeps() }
pub open spec fn a_n(a: Automerge) -> int { N() }
// the concrete fields agree with each other: graph invariant, `deps` holds the heads, the queue is well formed, the actor
// table lists the authors of the stored changes, and no queued change has the actor and number of a stored one
#[verifier::opaque]
pub open spec fn a_fields(a: Automerge) -> bool {
    &&& g_inv(a.change_graph) && staged_ok(a.staged)
    &&& forall|h: ChangeHash| #[trigger] a.deps@.contains(h) <==> is_head(a.change_graph.hashes@, h)
    &&& act_ok(a.actors.table@, a.change_graph) && seqs_new(a.staged.changes@, a.change_graph.hashes@)
    &&& forall|i: int| 0 <= i < a.actors.table@.len() ==> #[trigger] used(a.change_graph, i)
}
// Document invariant (assumed on entry, ensured by load_incremental).
// `chained` is a condition on the changes, not on the code: every change depends on its actor's previous change (hash.rs,
// chain_ok). The proofs below hold only under it.
pub open spec fn a_wf(a: Automerge) -> bool {
    M::wf(a_deps(a), a_n(a)) && M::closed(a_deps(a), a_doc(a)) && M::bounded(a_doc(a), a_n(a)) && M::bounded(a_queue(a), a_n(a))
    && a_queue(a).intersect(a_doc(a)) == ISet::<int>::empty()
    && (forall|c: int| #[trigger] a_queue(a).contains(c) ==> !a_deps(a)(c).subset_of(a_doc(a)))
    && a_fields(a) && chained(a_doc(a)) && chained(a_queue(a))
}
pub proof fn lemma_a_graph(a: Automerge) requires a_wf(a), ensures g_inv(a.change_graph), { reveal(a_fields); }
// In a document of chained changes each actor's later changes depend on all its earlier ones, as get_hashes needs.
pub proof fn lemma_a_linear(a: Automerge) requires a_wf(a), ensures actors_linear(a_doc(a)), { reveal(a_fields); lemma_linear(a.change_graph); }
// CONDITION on receiving message `m`: the 32-bit numbers of the change graph suffice (graph.rs, cap). Not checked by the
// real code.
pub open spec fn a_fits(a: Automerge, m: Message) -> bool { cap(a_doc(a).union(a_queue(a)).union(chunk_set(m.changes))) }
// The Bloom filter code is free of overflow only below this many changes (bloom.rs from_hashes).
pub open spec fn a_small(a: Automerge) -> bool { cg_size(a.change_graph) <= 0x0CCC_CCCC }
// The reader accepts the saved document. This is a condition on the operations, which are not modelled: the reader
// refuses a document whose text marks end before they begin, and nothing checks this when single changes are applied.
pub uninterp spec fn a_readable(a: Automerge) -> bool;
// ASSUMED of every `have` a peer receives: a non-empty Bloom filter has 1..=2^28 bytes.
pub open spec fn haves_ok(h: Seq<Have>) -> bool { forall|i: int| 0 <= i < h.len() ==> bloom_ok(#[trigger] h[i].bloom) }


// ---- closure facts used to link the get_hashes_to_send body to the model's `hashes_to_send` ----------
// [proved lemmas, no trust]
pub proof fn lemma_reach_ge(d: M::Deps, h: ISet<int>, k: nat)
    ensures h.subset_of(M::reach(d, h, k)),
    decreases k
{
    if k > 0 {
        lemma_reach_ge(d, h, (k - 1) as nat);
        let r = M::reach(d, h, (k - 1) as nat);
        assert forall|x: int| h.contains(x) implies M::reach(d, h, k).contains(x) by { assert(r.contains(x)); }
    }
}
// closure is below every closed superset
pub proof fn lemma_reach_sub(d: M::Deps, h: ISet<int>, k: nat, t: ISet<int>)
    requires h.subset_of(t), M::closed(d, t),
    ensures M::reach(d, h, k).subset_of(t),
    decreases k
{
    if k > 0 {
        lemma_reach_sub(d, h, (k - 1) as nat, t);
        let r = M::reach(d, h, (k - 1) as nat);
        assert forall|x: int| M::reach(d, h, k).contains(x) implies t.contains(x) by {
            if !r.contains(x) {
                let y = choose|y: int| r.contains(y) && #[trigger] d(y).contains(x);
                assert(t.contains(y));
            }
        }
    }
}
// elements first reached at step k+1 are small: y + k + 2 <= n
pub proof fn lemma_reach_new(d: M::Deps, n: int, h: ISet<int>, k: nat)
    requires M::wf(d, n), M::bounded(h, n),
    ensures forall|y: int| M::reach(d, h, (k + 1) as nat).contains(y) && !M::reach(d, h, k).contains(y) ==> 0 <= y && y + k + 2 <= n,
    decreases k
{
    let rk = M::reach(d, h, k);
    let rk1 = M::reach(d, h, (k + 1) as nat);
    assert forall|y: int| rk1.contains(y) && !rk.contains(y) implies 0 <= y && y + k + 2 <= n by {
        let z = choose|z: int| rk.contains(z) && #[trigger] d(z).contains(y);
        assert(0 <= y && y < z);
        if k == 0 {
            assert(h.contains(z));
        } else {
            lemma_reach_new(d, n, h, (k - 1) as nat);
            let rkm = M::reach(d, h, (k - 1) as nat);
            // z was not reached before step k, otherwise y would be in rk
            if rkm.contains(z) { assert(rk.contains(y)); }
            assert(rk.contains(z) && !rkm.contains(z));
        }
    }
}
pub proof fn lemma_closure_closed(d: M::Deps, n: int, h: ISet<int>)
    requires M::wf(d, n), M::bounded(h, n),
    ensures M::closed(d, M::closure(d, n, h)), h.subset_of(M::closure(d, n, h)),
{
    lemma_reach_ge(d, h, n as nat);
    lemma_reach_new(d, n, h, n as nat);
    let c = M::closure(d, n, h);
    assert forall|x: int, y: int| c.contains(x) && #[trigger] d(x).contains(y) implies c.contains(y) by {
        assert(M::reach(d, h, (n + 1) as nat).contains(y));
    }
}
// the set `sent` of the model's hashes_to_send, from the properties the code establishes
pub open spec fn m_sent(d: M::Deps, n: int, doc: ISet<int>, l: ISet<int>, miss: ISet<int>) -> ISet<int> {
    let hs = doc.difference(M::closure(d, n, l));
    ISet::new(|h: int| hs.contains(h) && exists|m: int| miss.contains(m) && M::closure(d, n, ISet::empty().insert(h)).contains(m))
}
pub proof fn lemma_s_to_miss(d: M::Deps, n: int, doc: ISet<int>, l: ISet<int>, miss: ISet<int>, s: ISet<int>, x: int)
    requires M::wf(d, n), M::closed(d, doc), M::bounded(doc, n), s.subset_of(doc),
        s.contains(x), forall|y: int| s.contains(y) ==> miss.contains(y) || exists|z: int| #[trigger] d(y).contains(z) && s.contains(z),
    ensures exists|m: int| miss.contains(m) && M::closure(d, n, ISet::empty().insert(x)).contains(m),
    decreases x,
{
    let sx = ISet::<int>::empty().insert(x);
    assert(M::bounded(sx, n));
    lemma_closure_closed(d, n, sx);
    if miss.contains(x) {
        assert(M::closure(d, n, sx).contains(x));
    } else {
        let y = choose|z: int| #[trigger] d(x).contains(z) && s.contains(z);
        assert(y < x);
        lemma_s_to_miss(d, n, doc, l, miss, s, y);
        let m = choose|m: int| miss.contains(m) && M::closure(d, n, ISet::empty().insert(y)).contains(m);
        let sy = ISet::<int>::empty().insert(y);
        assert(M::closure(d, n, sx).contains(y));
        assert(sy.subset_of(M::closure(d, n, sx)));
        lemma_reach_sub(d, sy, n as nat, M::closure(d, n, sx));
    }
}
pub proof fn lemma_chain(d: M::Deps, n: int, doc: ISet<int>, l: ISet<int>, s: ISet<int>, h: int, k: nat)
    requires M::wf(d, n), M::closed(d, doc), M::bounded(doc, n), l.subset_of(doc),
        doc.contains(h), !M::closure(d, n, l).contains(h),
        s.subset_of(doc.difference(M::closure(d, n, l))),
        forall|x: int, y: int| s.contains(x) && doc.difference(M::closure(d, n, l)).contains(y) && #[trigger] d(y).contains(x) ==> s.contains(y),
    ensures forall|y: int| M::reach(d, ISet::empty().insert(h), k).contains(y) ==> doc.contains(y) && (s.contains(y) ==> s.contains(h)),
    decreases k,
{
    let sh = ISet::<int>::empty().insert(h);
    if k > 0 {
        lemma_chain(d, n, doc, l, s, h, (k - 1) as nat);
        lemma_closure_closed(d, n, l);
        let r = M::reach(d, sh, (k - 1) as nat);
        assert forall|y: int| M::reach(d, sh, k).contains(y) implies doc.contains(y) && (s.contains(y) ==> s.contains(h)) by {
            if !r.contains(y) {
                let z = choose|z: int| r.contains(z) && #[trigger] d(z).contains(y);
                assert(doc.contains(z));
                assert(doc.contains(y));
                if s.contains(y) {
                    assert(!M::closure(d, n, l).contains(z));
                    assert(doc.difference(M::closure(d, n, l)).contains(z));
                    assert(s.contains(z));
                }
            }
        }
    }
}
pub proof fn lemma_sent_eq(d: M::Deps, n: int, doc: ISet<int>, l: ISet<int>, miss: ISet<int>, s: ISet<int>)
    requires M::wf(d, n), M::closed(d, doc), M::bounded(doc, n), l.subset_of(doc),
        miss.subset_of(doc.difference(M::closure(d, n, l))),
        s.subset_of(doc.difference(M::closure(d, n, l))), miss.subset_of(s),
        forall|x: int, y: int| s.contains(x) && doc.difference(M::closure(d, n, l)).contains(y) && #[trigger] d(y).contains(x) ==> s.contains(y),
        forall|y: int| s.contains(y) ==> miss.contains(y) || exists|z: int| #[trigger] d(y).contains(z) && s.contains(z),
    ensures s =~= m_sent(d, n, doc, l, miss),
{
    assert forall|x: int| s.contains(x) implies m_sent(d, n, doc, l, miss).contains(x) by {
        lemma_s_to_miss(d, n, doc, l, miss, s, x);
    }
    assert forall|h: int| m_sent(d, n, doc, l, miss).contains(h) implies s.contains(h) by {
        let m = choose|m: int| miss.contains(m) && M::closure(d, n, ISet::empty().insert(h)).contains(m);
        lemma_chain(d, n, doc, l, s, h, n as nat);
    }
}

// ---- message flags (copied; the bit constants are literals) -------------------------------------
// CHANGE [C4]: derive attributes dropped; constants written as literals instead of `1 << n`.
#[derive(Clone, Copy)]
pub struct MessageFlags(pub u8);
impl MessageFlags {
    pub const SYNC_RESET: u8 = 1;
    pub const READ_ONLY: u8 = 2;
    pub const SUPPORTS_SYNC_RESET: u8 = 4;
    pub fn new() -> (r: Self) ensures r.0 == 0u8 { Self(0) }
    pub fn contains(self, flag: u8) -> (r: bool) ensures r == (self.0 & flag != 0) { self.0 & flag != 0 }
    pub fn set(&mut self, flag: u8) ensures final(self).0 == (old(self).0 | flag) { self.0 |= flag; }
}

pub enum MessageVersion { V1, V2 }
pub enum Capability { MessageV1, MessageV2, SyncReset }

// ---- Message
pub struct Message {
    pub heads: Vec<ChangeHash>,
    pub need: Vec<ChangeHash>,
    pub have: Vec<Have>,
    pub changes: ChunkList,
    pub flags: Option<MessageFlags>,
    pub version: MessageVersion,
}

// ---- State (copied; BTreeSet kept)
pub struct State {
    pub shared_heads: Vec<ChangeHash>,
    pub last_sent_heads: Vec<ChangeHash>,
    pub their_heads: Option<Vec<ChangeHash>>,
    pub their_need: Option<Vec<ChangeHash>>,
    pub their_have: Option<Vec<Have>>,
    pub sent_hashes: BTreeSet<ChangeHash>,
    pub in_flight: bool,
    pub have_responded: bool,
    pub their_capabilities: Option<Vec<Capability>>,
    pub read_only: bool,
    pub peer_read_only: bool,
    pub needs_reset: bool,
}

// ---- document operations (the two trusted ones) -----------------------------------------------------------
impl Automerge {
    // PROVED [T6, T7, T11]: get_heads, has_change, missing_deps_from and filter_changes are in doc.rs.
    // PROVED [T8]: `get_hashes_to_send` is proved in hts.rs (same impl, module with the hash-container axioms).
    // TRUSTED [T9]: the changes for a set of applied hashes
    #[verifier::external_body]
    pub fn get_changes_by_hashes(&self, hashes: &Vec<ChangeHash>) -> (r: Result<Vec<Change>, AutomergeError>)
        requires vset(hashes@).subset_of(a_doc(*self)),
        ensures r is Ok, r is Ok ==> chgs_set(r->Ok_0@) == vset(hashes@) && chgs_ok(r->Ok_0@),
    { unimplemented!() }
    // TRUSTED [T14]: the saved document encodes the applied changes and also the queued ones (`save` uses the default
    // options, and with `retain_orphans` the raw bytes of the queue follow the document).
    #[verifier::external_body]
    pub fn save(&self) -> (r: Vec<u8>) requires a_readable(*self), ensures bytes_set(r@) == a_doc(*self).union(a_queue(*self)), whole(r@), { unimplemented!() }
    // PROVED [T10] except parsing and the empty document: load_incremental_log_patches is in apply.rs.
}

// PROVED [T12, T13] (were external_body): advance_heads and union_sorted.
// CHANGE [C8]: advance_heads takes Vec<ChangeHash> instead of HashSets (no HashSet in verified code).
// CHANGE [C10]: the original builds a std HashSet and calls `sort()` (resp. itertools `unique().sorted()`); here the
// result is built by sorted insertion without duplicates (`insert_unique`), proved to be strictly sorted with the
// set the original computes. The std HashSet/sort/itertools code is not verified: only this reimplementation is.
pub fn contains_vec(v: &Vec<ChangeHash>, x: ChangeHash) -> (r: bool) ensures r == vset(v@).contains(rank(x))
{
    let mut i = 0;
    while i < v.len()
        invariant 0 <= i <= v.len(), forall|j: int| 0 <= j < i ==> v@[j] != x,
        decreases v.len() - i
    { if v[i] == x { return true; } i += 1; }
    false
}
pub fn insert_unique(v: &mut Vec<ChangeHash>, x: ChangeHash)
    requires sorted_strict(old(v)@),
    ensures sorted_strict(final(v)@), vset(final(v)@) == vset(old(v)@).insert(rank(x)),
{
    let mut i = 0;
    while i < v.len() && hash_lt(&v[i], &x)
        invariant 0 <= i <= v.len(), sorted_strict(v@), *v == *old(v), forall|j: int| 0 <= j < i ==> hlt(v@[j], x),
        decreases v.len() - i
    { i += 1; }
    if i < v.len() && v[i] == x { proof { assert(vset(v@).insert(rank(x)) =~= vset(v@)); assert(rank(v@[i as int]) == rank(x)); } return; }
    proof { if i < v.len() { assert(!hlt(v@[i as int], x)); } }
    let ghost old_s = v@;
    v.insert(i, x);
    proof {
        assert(v@ =~= old_s.insert(i as int, x));
        assert forall|a: int, b: int| 0 <= a < b < v@.len() implies hlt(v@[a], v@[b]) by {
            if b < i as int { assert(v@[a] == old_s[a]); assert(v@[b] == old_s[b]); }
            else if b == i as int { assert(v@[b] == x); assert(v@[a] == old_s[a]); }
            else if a < i as int { assert(v@[a] == old_s[a]); assert(v@[b] == old_s[b - 1]); assert(old_s[b - 1] == old_s[i as int] || hlt(old_s[i as int], old_s[b - 1])); }
            else if a == i as int { assert(v@[a] == x); assert(v@[b] == old_s[b - 1]); assert(old_s[b - 1] == old_s[i as int] || hlt(old_s[i as int], old_s[b - 1])); }
            else { assert(v@[a] == old_s[a - 1]); assert(v@[b] == old_s[b - 1]); }
        }
        assert(vset(v@) =~= vset(old_s).insert(rank(x))) by {
            assert forall|y: int| vset(v@).contains(y) implies vset(old_s).insert(rank(x)).contains(y) by {
                let k = choose|k: int| 0 <= k < v@.len() && rank(v@[k]) == y;
                if k < i as int { assert(rank(old_s[k]) == y); } else if k > i as int { assert(rank(old_s[k - 1]) == y); }
            }
            assert forall|y: int| vset(old_s).insert(rank(x)).contains(y) implies vset(v@).contains(y) by {
                if y == rank(x) { assert(rank(v@[i as int]) == y); }
                else {
                    let k = choose|k: int| 0 <= k < old_s.len() && rank(old_s[k]) == y;
                    if k < i as int { assert(rank(v@[k]) == y); } else { assert(rank(v@[k + 1]) == y); }
                }
            }
        }
    }
}
pub fn advance_heads(my_old_heads: &Vec<ChangeHash>, my_new_heads: &Vec<ChangeHash>, our_old_shared_heads: &Vec<ChangeHash>) -> (r: Vec<ChangeHash>)
    ensures sorted_strict(r@),
        vset(r@) == vset(my_new_heads@).difference(vset(my_old_heads@)).union(vset(our_old_shared_heads@).intersect(vset(my_new_heads@))),
{
    let mut advanced_heads: Vec<ChangeHash> = Vec::new();
    let mut i = 0;
    while i < my_new_heads.len()
        invariant 0 <= i <= my_new_heads.len(), sorted_strict(advanced_heads@),
            vset(advanced_heads@) == ISet::new(|x: int| exists|j: int| 0 <= j < i && rank(my_new_heads@[j]) == x && !vset(my_old_heads@).contains(x)),
        decreases my_new_heads.len() - i
    {
        let head = my_new_heads[i];
        if !contains_vec(my_old_heads, head) {
            insert_unique(&mut advanced_heads, head);
        }
        i += 1;
        proof { assert(vset(advanced_heads@) =~= ISet::new(|x: int| exists|j: int| 0 <= j < i && rank(my_new_heads@[j]) == x && !vset(my_old_heads@).contains(x))); }
    }
    let ghost first = vset(advanced_heads@);
    let mut k = 0;
    while k < our_old_shared_heads.len()
        invariant 0 <= k <= our_old_shared_heads.len(), sorted_strict(advanced_heads@),
            vset(advanced_heads@) == first.union(ISet::new(|x: int| exists|j: int| 0 <= j < k && rank(our_old_shared_heads@[j]) == x && vset(my_new_heads@).contains(x))),
            first == ISet::new(|x: int| exists|j: int| 0 <= j < my_new_heads.len() && rank(my_new_heads@[j]) == x && !vset(my_old_heads@).contains(x)),
        decreases our_old_shared_heads.len() - k
    {
        let head = our_old_shared_heads[k];
        if contains_vec(my_new_heads, head) {
            insert_unique(&mut advanced_heads, head);
        }
        k += 1;
        proof { assert(vset(advanced_heads@) =~= first.union(ISet::new(|x: int| exists|j: int| 0 <= j < k && rank(our_old_shared_heads@[j]) == x && vset(my_new_heads@).contains(x)))); }
    }
    proof {
        assert(vset(advanced_heads@) =~= vset(my_new_heads@).difference(vset(my_old_heads@)).union(vset(our_old_shared_heads@).intersect(vset(my_new_heads@)))) by {
            assert forall|x: int| vset(advanced_heads@).contains(x) implies
                vset(my_new_heads@).difference(vset(my_old_heads@)).union(vset(our_old_shared_heads@).intersect(vset(my_new_heads@))).contains(x) by {
                if first.contains(x) { let j = choose|j: int| 0 <= j < my_new_heads.len() && rank(my_new_heads@[j]) == x && !vset(my_old_heads@).contains(x); assert(rank(my_new_heads@[j]) == x); }
                else { let j = choose|j: int| 0 <= j < k && rank(our_old_shared_heads@[j]) == x && vset(my_new_heads@).contains(x); assert(rank(our_old_shared_heads@[j]) == x); }
            }
            assert forall|x: int| vset(my_new_heads@).difference(vset(my_old_heads@)).union(vset(our_old_shared_heads@).intersect(vset(my_new_heads@))).contains(x) implies
                vset(advanced_heads@).contains(x) by {
                if vset(my_new_heads@).difference(vset(my_old_heads@)).contains(x) {
                    let j = choose|j: int| 0 <= j < my_new_heads.len() && rank(my_new_heads@[j]) == x;
                    assert(first.contains(x));
                } else {
                    let j = choose|j: int| 0 <= j < our_old_shared_heads.len() && rank(our_old_shared_heads@[j]) == x;
                    assert(0 <= j < k && rank(our_old_shared_heads@[j]) == x && vset(my_new_heads@).contains(x));
                }
            }
        }
    }
    advanced_heads
}

// CHANGE [C9], [C10]: replaces `shared_heads.iter().chain(known_heads).copied().unique().sorted().collect()` (itertools).
pub fn union_sorted(a: &Vec<ChangeHash>, b: &Vec<ChangeHash>) -> (r: Vec<ChangeHash>)
    ensures sorted_strict(r@), vset(r@) == vset(a@).union(vset(b@)),
{
    let mut r: Vec<ChangeHash> = Vec::new();
    let mut i = 0;
    while i < a.len()
        invariant 0 <= i <= a.len(), sorted_strict(r@), vset(r@) == vset(a@.take(i as int)),
        decreases a.len() - i
    {
        proof { if i == 0 { assert(vset(a@.take(0)) =~= ISet::<int>::empty()); } }
        insert_unique(&mut r, a[i]);
        proof { assert(a@.take(i as int + 1) =~= a@.take(i as int).push(a[i as int])); lemma_vset_push(a@.take(i as int), a[i as int]); }
        i += 1;
    }
    proof { assert(a@.take(a.len() as int) =~= a@); assert(vset(b@.take(0)) =~= ISet::<int>::empty()); assert(vset(r@) =~= vset(a@).union(vset(b@.take(0)))); }
    let mut k = 0;
    while k < b.len()
        invariant 0 <= k <= b.len(), sorted_strict(r@), vset(r@) == vset(a@).union(vset(b@.take(k as int))),
        decreases b.len() - k
    {
        insert_unique(&mut r, b[k]);
        proof { assert(b@.take(k as int + 1) =~= b@.take(k as int).push(b[k as int])); lemma_vset_push(b@.take(k as int), b[k as int]);
            assert(vset(r@) =~= vset(a@).union(vset(b@.take(k as int + 1)))); }
        k += 1;
    }
    proof { assert(b@.take(b.len() as int) =~= b@); }
    r
}
// view of a BTreeSet as a set of ints
pub open spec fn bset(s: BTreeSet<ChangeHash>) -> ISet<int> { rset(s@) }
pub open spec fn abs_opt_set(o: Option<Vec<ChangeHash>>) -> ISet<int> { match o { Some(v) => vset(v@), None => ISet::empty() } }

// =====================================================================================
// Part B/C: copied code with conformance specs
// =====================================================================================

// ---- helpers introduced by CHANGE (verified, not trusted) -------------------------------------------
// CHANGE [C25]: `a == b` on Vec<ChangeHash> replaced by `vec_eq` (Verus has no spec for Vec's PartialEq).
pub fn vec_eq(a: &Vec<ChangeHash>, b: &Vec<ChangeHash>) -> (r: bool) ensures r == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant 0 <= i <= a.len(), a.len() == b.len(), forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

// CHANGE [C10]: replaces `our_need.iter().all(|hash| their_heads_set.contains(hash))`
pub fn all_in_opt(need: &Vec<ChangeHash>, their: &Option<Vec<ChangeHash>>) -> (r: bool)
    ensures r == vset(need@).subset_of(abs_opt_set(*their)),
{
    let mut i = 0;
    while i < need.len()
        invariant 0 <= i <= need.len(), forall|j: int| 0 <= j < i ==> abs_opt_set(*their).contains(rank(need@[j])),
        decreases need.len() - i,
    {
        let ok = match their { Some(t) => t.contains(&need[i]), None => false };
        if !ok {
            assert(!vset(need@).subset_of(abs_opt_set(*their))) by {
                assert(vset(need@).contains(rank(need@[i as int])));
                if let Some(t) = their { assert(!t@.contains(need@[i as int])) by { if t@.contains(need@[i as int]) { let q = choose|q: int| 0 <= q < t@.len() && t@[q] == need@[i as int]; assert(t@[q].eq_spec(&need@[i as int])); } } assert(!vset(t@).contains(rank(need@[i as int]))) by {
                    if vset(t@).contains(rank(need@[i as int])) { let k = choose|k: int| 0 <= k < t@.len() && rank(t@[k]) == rank(need@[i as int]); assert(t@[k] == need@[i as int]); }
                } }
            }
            return false;
        }
        i += 1;
    }
    assert(vset(need@).subset_of(abs_opt_set(*their))) by {
        assert forall|x: int| vset(need@).contains(x) implies abs_opt_set(*their).contains(x) by {
            let k = choose|k: int| 0 <= k < need@.len() && rank(need@[k]) == x;
            assert(abs_opt_set(*their).contains(rank(need@[k])));
        }
    }
    true
}

impl Automerge {
    // CHANGE [C11]: replaces `v.iter().all(|hash| self.has_change(hash))`
    pub fn has_all(&self, v: &Vec<ChangeHash>) -> (r: bool)
        requires a_wf(*self),
        ensures r == vset(v@).subset_of(a_doc(*self)),
    {
        let mut i = 0;
        while i < v.len()
            invariant a_wf(*self), 0 <= i <= v.len(), forall|j: int| 0 <= j < i ==> a_doc(*self).contains(rank(v@[j])),
            decreases v.len() - i,
        {
            if !self.has_change(&v[i]) {
                assert(vset(v@).contains(rank(v@[i as int])));
                return false;
            }
            i += 1;
        }
        assert forall|x: int| vset(v@).contains(x) implies a_doc(*self).contains(x) by {
            let k = choose|k: int| 0 <= k < v@.len() && rank(v@[k]) == x;
            assert(a_doc(*self).contains(rank(v@[k])));
        }
        true
    }

    // CHANGE [C12]: replaces `heads.iter().filter(|head| self.has_change(head)).collect::<Vec<_>>()`
    // The length test `known_heads.len() == message_heads.len()` then means "all heads are known".
    pub fn known_heads(&self, heads: &Vec<ChangeHash>) -> (r: Vec<ChangeHash>)
        requires a_wf(*self),
        ensures vset(r@) == vset(heads@).intersect(a_doc(*self)),
            (r@.len() == heads@.len()) == vset(heads@).subset_of(a_doc(*self)),
    {
        let mut r: Vec<ChangeHash> = Vec::new();
        let mut i = 0;
        while i < heads.len()
            invariant a_wf(*self), 0 <= i <= heads.len(),
                forall|x: int| vset(r@).contains(x) <==> (exists|j: int| 0 <= j < i && rank(heads@[j]) == x && a_doc(*self).contains(x)),
                r@.len() <= i,
                (r@.len() == i) <==> (forall|j: int| 0 <= j < i ==> a_doc(*self).contains(rank(heads@[j]))),
            decreases heads.len() - i,
        {
            if self.has_change(&heads[i]) {
                let ghost r0 = r@;
                r.push(heads[i]);
                assert forall|x: int| vset(r@).contains(x) <==> (exists|j: int| 0 <= j < i + 1 && rank(heads@[j]) == x && a_doc(*self).contains(x)) by {
                    if vset(r@).contains(x) {
                        let k = choose|k: int| 0 <= k < r@.len() && rank(r@[k]) == x;
                        if k < r0.len() { assert(vset(r0).contains(x)); } else { assert(rank(heads@[i as int]) == x); }
                    }
                    if exists|j: int| 0 <= j < i + 1 && rank(heads@[j]) == x && a_doc(*self).contains(x) {
                        let j = choose|j: int| 0 <= j < i + 1 && rank(heads@[j]) == x && a_doc(*self).contains(x);
                        if j < i { assert(vset(r0).contains(x)); let k = choose|k: int| 0 <= k < r0.len() && rank(r0[k]) == x; assert(r@[k] == r0[k]); }
                        else { assert(rank(r@[r0.len() as int]) == x); }
                    }
                }
            }
            i += 1;
        }
        assert forall|x: int| vset(r@).contains(x) <==> (vset(heads@).contains(x) && a_doc(*self).contains(x)) by {
            if vset(r@).contains(x) { let j = choose|j: int| 0 <= j < i && rank(heads@[j]) == x && a_doc(*self).contains(x); assert(heads@[j] == heads@[j]); }
            if vset(heads@).contains(x) && a_doc(*self).contains(x) { let j = choose|j: int| 0 <= j < heads@.len() && rank(heads@[j]) == x; }
        }
        assert(vset(r@) =~= vset(heads@).intersect(a_doc(*self)));
        assert((r@.len() == heads@.len()) == vset(heads@).subset_of(a_doc(*self))) by {
            if vset(heads@).subset_of(a_doc(*self)) {
                assert forall|j: int| 0 <= j < heads@.len() implies a_doc(*self).contains(rank(heads@[j])) by { assert(vset(heads@).contains(rank(heads@[j]))); }
            } else {
                let x = choose|x: int| vset(heads@).contains(x) && !a_doc(*self).contains(x);
                let j = choose|j: int| 0 <= j < heads@.len() && rank(heads@[j]) == x;
                assert(!a_doc(*self).contains(rank(heads@[j])));
            }
        }
        r
    }
}

// CHANGE [C13]: replaces `all_hashes.into_iter().filter(|hash| !sent.contains(hash)).collect()`
pub fn filter_unsent(all_hashes: Vec<ChangeHash>, sent: &BTreeSet<ChangeHash>) -> (r: Vec<ChangeHash>)
    ensures vset(r@) == vset(all_hashes@).difference(bset(*sent)),
{
    let mut r: Vec<ChangeHash> = Vec::new();
    let mut i = 0;
    while i < all_hashes.len()
        invariant 0 <= i <= all_hashes.len(),
            forall|x: int| vset(r@).contains(x) <==> (exists|j: int| 0 <= j < i && rank(all_hashes@[j]) == x && !bset(*sent).contains(x)),
        decreases all_hashes.len() - i,
    {
        let h = all_hashes[i];
        if !sent.contains(&h) {
            let ghost r0 = r@;
            r.push(h);
            assert forall|x: int| vset(r@).contains(x) <==> (exists|j: int| 0 <= j < i + 1 && rank(all_hashes@[j]) == x && !bset(*sent).contains(x)) by {
                if vset(r@).contains(x) {
                    let k = choose|k: int| 0 <= k < r@.len() && rank(r@[k]) == x;
                    if k < r0.len() { assert(vset(r0).contains(x)); } else { assert(rank(h) == x); }
                }
                if exists|j: int| 0 <= j < i + 1 && rank(all_hashes@[j]) == x && !bset(*sent).contains(x) {
                    let j = choose|j: int| 0 <= j < i + 1 && rank(all_hashes@[j]) == x && !bset(*sent).contains(x);
                    if j < i { assert(vset(r0).contains(x)); let k = choose|k: int| 0 <= k < r0.len() && rank(r0[k]) == x; assert(r@[k] == r0[k]); }
                    else { assert(rank(r@[r0.len() as int]) == x); }
                }
            }
        } else {
            assert forall|x: int| vset(r@).contains(x) <==> (exists|j: int| 0 <= j < i + 1 && rank(all_hashes@[j]) == x && !bset(*sent).contains(x)) by {
                if exists|j: int| 0 <= j < i + 1 && rank(all_hashes@[j]) == x && !bset(*sent).contains(x) {
                    let j = choose|j: int| 0 <= j < i + 1 && rank(all_hashes@[j]) == x && !bset(*sent).contains(x);
                    if j == i { assert(bset(*sent).contains(rank(h))); }
                }
            }
        }
        i += 1;
    }
    assert(vset(r@) =~= vset(all_hashes@).difference(bset(*sent))) by {
        assert forall|x: int| vset(r@).contains(x) <==> (vset(all_hashes@).contains(x) && !bset(*sent).contains(x)) by {
            if vset(all_hashes@).contains(x) && !bset(*sent).contains(x) { let j = choose|j: int| 0 <= j < all_hashes@.len() && rank(all_hashes@[j]) == x; }
        }
    }
    r
}

// CHANGE [C14]: replaces `sync_state.sent_hashes.extend(message_builder.hashes())` (BTreeSet::extend has no vstd spec).
pub fn extend_hashes(set: &mut BTreeSet<ChangeHash>, hashes: &Vec<ChangeHash>)
    ensures bset(*final(set)) == bset(*old(set)).union(vset(hashes@)),
{
    let mut i = 0;
    while i < hashes.len()
        invariant 0 <= i <= hashes.len(),
            bset(*set) == bset(*old(set)).union(ISet::new(|x: int| exists|j: int| 0 <= j < i && rank(hashes@[j]) == x)),
        decreases hashes.len() - i,
    {
        let ghost s0 = *set;
        set.insert(hashes[i]);
        assert(bset(*set) =~= bset(*old(set)).union(ISet::new(|x: int| exists|j: int| 0 <= j < i + 1 && rank(hashes@[j]) == x))) by {
            assert(set@ == s0@.insert(hashes@[i as int]));
            assert forall|x: int| bset(*set).contains(x) <==> (bset(*old(set)).contains(x) || exists|j: int| 0 <= j < i + 1 && rank(hashes@[j]) == x) by {
                if bset(*set).contains(x) {
                    let k = choose|k: ChangeHash| set@.contains(k) && rank(k) == x;
                    if k != hashes@[i as int] { assert(s0@.contains(k)); assert(bset(s0).contains(x)); } else { assert(rank(hashes@[i as int]) == x); }
                }
                if bset(*old(set)).contains(x) { assert(bset(s0).contains(x)); let k = choose|k: ChangeHash| s0@.contains(k) && rank(k) == x; assert(set@.contains(k)); }
                if exists|j: int| 0 <= j < i + 1 && rank(hashes@[j]) == x {
                    let j = choose|j: int| 0 <= j < i + 1 && rank(hashes@[j]) == x;
                    if j < i { assert(bset(s0).contains(x)); let k = choose|k: ChangeHash| s0@.contains(k) && rank(k) == x; assert(set@.contains(k)); }
                    else { assert(set@.contains(hashes@[i as int])); }
                }
            }
        }
        i += 1;
    }
    assert(bset(*set) =~= bset(*old(set)).union(vset(hashes@))) by {
        assert(ISet::new(|x: int| exists|j: int| 0 <= j < hashes@.len() && rank(hashes@[j]) == x) =~= vset(hashes@));
    }
}

// =====================================================================================
// State methods (copied)
// =====================================================================================
impl State {
    // CHANGE [C15]: `.as_ref().map(|caps| caps.contains(&Capability::X)).unwrap_or(false)` written as a match + loop helper.
    pub fn supports_v2_messages(&self) -> (r: bool) ensures r == st_v2(*self),
    {
        match &self.their_capabilities {
            Some(caps) => has_cap(caps, 1),
            None => false,
        }
    }
    pub(crate) fn peer_supports_sync_reset(&self) -> (r: bool) ensures r == st_sr(*self),
    {
        match &self.their_capabilities {
            Some(caps) => has_cap(caps, 2),
            None => false,
        }
    }
    pub fn is_peer_read_only(&self) -> (r: bool) ensures r == self.peer_read_only,
    {
        self.peer_read_only
    }
    // CHANGE [C16]: `self.their_heads == Some(vec![])` kept; vec![] is `Vec::new()`.
    pub(crate) fn send_doc(&self) -> (r: bool) ensures r ==> st_v2(*self) && self.their_heads is Some && self.their_heads->Some_0@.len() == 0,
    {
        let empty = match &self.their_heads { Some(h) => h.len() == 0, None => false };
        empty && self.supports_v2_messages()
    }
    // CHANGE [C17]: `?` replaced by match; slices from Vec::as_slice.
    pub(crate) fn their(&self) -> (r: Option<(&[Have], &[ChangeHash])>)
        ensures (self.their_have is Some && self.their_need is Some) == (r is Some),
            r is Some ==> (r->Some_0.0@ == self.their_have->Some_0@ && r->Some_0.1@ == self.their_need->Some_0@),
    {
        let have = match self.their_have.as_ref() { Some(h) => h, None => return None };
        let need = match self.their_need.as_ref() { Some(n) => n, None => return None };
        Some((have.as_slice(), need.as_slice()))
    }

    /// Tell the state that a reply from the peer is overdue, so a message may have been lost.
    /// (This is the proposed fix; the model's Timeout step.)
    pub fn on_timeout(&mut self)
        ensures
            abs_state(*final(self)) == M::tmo(abs_state(*old(self))),
            final(self).read_only == old(self).read_only, final(self).peer_read_only == old(self).peer_read_only,
            final(self).their_capabilities == old(self).their_capabilities,
            forall|a: Automerge| st_wf(*final(self), a) == st_wf(*old(self), a),
    {
        self.sent_hashes.clear();
        self.in_flight = false;
        proof { assert(bset(self.sent_hashes) =~= ISet::<int>::empty()); assert(abs_state(*self) =~= M::tmo(abs_state(*old(self)))); }
    }
}

// capability test helper for [C15]; which: 1 = MessageV2, 2 = SyncReset
pub open spec fn cap_is(c: Capability, which: int) -> bool {
    match c { Capability::MessageV2 => which == 1, Capability::SyncReset => which == 2, Capability::MessageV1 => false }
}
pub open spec fn st_v2(s: State) -> bool { match s.their_capabilities { Some(c) => exists|i: int| 0 <= i < c@.len() && cap_is(c@[i], 1), None => false } }
pub open spec fn st_sr(s: State) -> bool { match s.their_capabilities { Some(c) => exists|i: int| 0 <= i < c@.len() && cap_is(c@[i], 2), None => false } }
pub fn has_cap(caps: &Vec<Capability>, which: u8) -> (r: bool)
    requires which == 1 || which == 2,
    ensures r == (exists|i: int| 0 <= i < caps@.len() && cap_is(caps@[i], which as int)),
{
    let mut i = 0;
    while i < caps.len()
        invariant 0 <= i <= caps.len(), forall|j: int| 0 <= j < i ==> !cap_is(caps@[j], which as int),
        decreases caps.len() - i,
    {
        let hit = match &caps[i] { Capability::MessageV2 => which == 1, Capability::SyncReset => which == 2, Capability::MessageV1 => false };
        if hit { return true; }
        i += 1;
    }
    false
}

// =====================================================================================
// Message::reset (copied)
// =====================================================================================
impl Message {
    pub(crate) fn reset(our_heads: Vec<ChangeHash>) -> (r: Message)
        ensures r.heads@ == our_heads@, r.need@.len() == 0, r.have@.len() == 1, r.have@[0].last_sync@.len() == 0,
            bloom_ok(r.have@[0].bloom), bloom_set(r.have@[0].bloom) == ISet::<int>::empty(), chunk_set(r.changes) == ISet::<int>::empty(), chunks_ok(r.changes), whole(flat(r.changes.0@)),
            r.flags is Some && r.flags->Some_0.0 == 4u8,
    {
        Message {
            heads: our_heads,
            need: Vec::new(),
            have: vec![Have::default()],
            changes: ChunkList::empty(),
            flags: {
                let mut f = MessageFlags::new();
                f.set(MessageFlags::SUPPORTS_SYNC_RESET);
                assert((0u8 | 4u8) == 4u8) by (bit_vector);
                Some(f)
            },
            version: MessageVersion::V1,
        }
    }
}

// =====================================================================================
// Part C: abstraction function and invariants
// =====================================================================================
pub open spec fn abs_vec_opt(o: Option<Vec<ChangeHash>>) -> Option<ISet<int>> { match o { Some(v) => Some(vset(v@)), None => None } }
// The part of the abstraction that does not need the document.
pub open spec fn abs_state(s: State) -> M::Peer {
    M::Peer {
        doc: ISet::empty(), queue: ISet::empty(),
        shared_heads: vset(s.shared_heads@), last_sent_heads: vset(s.last_sent_heads@),
        their_heads: abs_vec_opt(s.their_heads), their_need: abs_vec_opt(s.their_need),
        their_have: match s.their_have { Some(v) => Some(abs_haves(v@)), None => None },
        sent_hashes: bset(s.sent_hashes), in_flight: s.in_flight, have_responded: s.have_responded, needs_reset: s.needs_reset,
    }
}
pub open spec fn abs_peer(a: Automerge, s: State) -> M::Peer {
    M::Peer { doc: a_doc(a), queue: a_queue(a), ..abs_state(s) }
}
pub open spec fn abs_msg(m: Message) -> M::Msg {
    M::Msg { heads: vset(m.heads@), need: vset(m.need@), have: abs_haves(m.have@), changes: chunk_set(m.changes) }
}
// State invariant (assumed on entry, preserved):
// - last_sent_heads and their_heads are strictly sorted (so Vec equality is set equality)
// - shared_heads are applied changes (so get_hashes is only asked about known hashes)
// - at most one `have` (all of them are used by get_hashes_to_send, only the first is checked by the reset test)
pub open spec fn st_wf(s: State, a: Automerge) -> bool {
    sorted_strict(s.last_sent_heads@)
    && (match s.their_heads { Some(h) => sorted_strict(h@), None => true })
    && vset(s.shared_heads@).subset_of(a_doc(a))
    && (match s.their_have { Some(h) => h@.len() <= 1 && haves_ok(h@), None => true })
}
// Messages that receive_sync_message is proved for: heads sorted, at most one have, change hashes below n; the flags (if present) do
// not carry READ_ONLY (not modelled).
pub open spec fn msg_acc(m: Message, a: Automerge) -> bool {
    sorted_strict(m.heads@) && m.have@.len() <= 1 && haves_ok(m.have@) && msg_chunks_ok(m) && M::bounded(chunk_set(m.changes), a_n(a)) && chained(chunk_set(m.changes))
    && (match m.flags { Some(f) => f.0 & 2 == 0, None => true })
}
// the message carries the flag SYNC_RESET: the receiver first forgets which changes it sent
pub open spec fn msg_sr(m: Message) -> bool { match m.flags { Some(f) => f.0 & 1 != 0, None => false } }
pub open spec fn seen(p: M::Peer, m: Message) -> M::Peer { if msg_sr(m) { M::Peer { sent_hashes: ISet::empty(), ..p } } else { p } }
// The messages of the two-peer model (model.rs): also without SYNC_RESET.
pub open spec fn msg_wf(m: Message, a: Automerge) -> bool { msg_acc(m, a) && !msg_sr(m) }
// What a generated message must satisfy so that the peer may call receive_sync_message on it (see msg_wf): the
// heads are sorted and the flags carry neither SYNC_RESET nor READ_ONLY. (bounded changes and <= 1 have follow from gen_post.)
pub open spec fn out_wf(r: Option<Message>) -> bool {
    match r { None => true, Some(m) => sorted_strict(m.heads@) && haves_ok(m.have@) && msg_chunks_ok(m) && (match m.flags { Some(f) => f.0 & 1 == 0 && f.0 & 2 == 0, None => true }) }
}
// What every generated message satisfies, also one with SYNC_RESET
pub open spec fn out_acc(r: Option<Message>) -> bool {
    match r { None => true, Some(m) => sorted_strict(m.heads@) && haves_ok(m.have@) && msg_chunks_ok(m) && (match m.flags { Some(f) => f.0 & 2 == 0, None => true }) }
}
// Fragment of generate_sync_message that the model describes: no read-only mode (either side). Peer capabilities
// (MessageV2, SyncReset) are unrestricted: whole-document sends are the model's GenDoc step.
// the model's `fake` flag: the peer is not known to support SYNC_RESET
pub open spec fn fake_of(s: State) -> bool { !st_sr(s) }
pub open spec fn gen_frag(s: State) -> bool { !s.read_only && !s.peer_read_only }

pub open spec fn opt_set_eq(o: Option<Vec<ChangeHash>>) -> bool { M::opt_set(abs_vec_opt(o)) == abs_opt_set(o) }
pub open spec fn gen_msg_ok(p: M::Peer, r: Option<Message>, om: Option<M::Msg>) -> bool {
    match (r, om) {
        (None, None) => true,
        (Some(m), Some(mm)) => abs_msg(m) == mm,   // [M1 closed] the model's reset message has the code's one empty Have
        _ => false,
    }
}

// =====================================================================================
// lemmas
// =====================================================================================
// Strictly sorted vectors with the same elements are equal (so Vec == is set ==).
pub proof fn lemma_sorted_eq(a: Seq<ChangeHash>, b: Seq<ChangeHash>)
    requires sorted_strict(a), sorted_strict(b), vset(a) == vset(b),
    ensures a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 { assert(vset(b).contains(rank(b[0]))); assert(vset(a).contains(rank(b[0]))); }
        assert(b.len() == 0);
    } else {
        assert(vset(a).contains(rank(a.last())));
        assert(vset(b).contains(rank(a.last())));
        assert(b.len() > 0) by { if b.len() == 0 { } }
        assert(vset(b).contains(rank(b.last())));
        assert(vset(a).contains(rank(b.last())));
        let kb = choose|k: int| 0 <= k < b.len() && rank(b[k]) == rank(a.last());
        let ka = choose|k: int| 0 <= k < a.len() && rank(a[k]) == rank(b.last());
        assert(a[ka] == a.last() || hlt(a[ka], a.last())); assert(b[kb] == b.last() || hlt(b[kb], b.last()));
        assert(a.last() == b.last());
        let a2 = a.drop_last(); let b2 = b.drop_last();
        assert(sorted_strict(a2)); assert(sorted_strict(b2));
        assert(vset(a2) =~= vset(b2)) by {
            assert forall|x: int| vset(a2).contains(x) <==> vset(b2).contains(x) by {
                if vset(a2).contains(x) {
                    let i = choose|i: int| 0 <= i < a2.len() && rank(a2[i]) == x;
                    assert(vset(a).contains(x)); let j = choose|j: int| 0 <= j < b.len() && rank(b[j]) == x;
                    if j == b.len() - 1 { assert(hlt(a[i], a[a.len() - 1])); assert(false); }
                    assert(b2[j] == b[j]);
                }
                if vset(b2).contains(x) {
                    let i = choose|i: int| 0 <= i < b2.len() && rank(b2[i]) == x;
                    assert(vset(b).contains(x)); let j = choose|j: int| 0 <= j < a.len() && rank(a[j]) == x;
                    if j == a.len() - 1 { assert(hlt(b[i], b[b.len() - 1])); assert(false); }
                    assert(a2[j] == a[j]);
                }
            }
        }
        lemma_sorted_eq(a2, b2);
        assert(a =~= a2.push(a.last())); assert(b =~= b2.push(b.last()));
        assert(a =~= b);
    }
}
pub proof fn lemma_reach_empty(d: M::Deps, k: nat)
    ensures M::reach(d, ISet::<int>::empty(), k) == ISet::<int>::empty(),
    decreases k,
{
    if k == 0 { } else {
        lemma_reach_empty(d, (k - 1) as nat);
        assert(M::reach(d, ISet::<int>::empty(), k) =~= ISet::<int>::empty());
    }
}
pub proof fn lemma_hts_subset(d: M::Deps, n: int, s: ISet<int>, have: Seq<M::Have>, need: ISet<int>)
    ensures M::hashes_to_send(d, n, s, have, need).subset_of(s),
{
    let hts = M::hashes_to_send(d, n, s, have, need);
    assert forall|x: int| hts.contains(x) implies s.contains(x) by {}
}


// draining a queue in which nothing is ready changes nothing
pub proof fn lemma_drain_nothing(d: M::Deps, n: int, s: ISet<int>, q: ISet<int>, s2: ISet<int>)
    requires M::wf(d, n), M::drain_ok(d, s, q, s2), forall|c: int| #[trigger] q.contains(c) ==> !d(c).subset_of(s),
    ensures s2 == s,
{
    assert forall|c: int| s2.contains(c) implies s.contains(c) by { lemma_drain_nothing_at(d, n, s, q, s2, c); }
    assert(s2 =~= s);
}
proof fn lemma_drain_nothing_at(d: M::Deps, n: int, s: ISet<int>, q: ISet<int>, s2: ISet<int>, c: int)
    requires M::wf(d, n), M::drain_ok(d, s, q, s2), forall|c: int| #[trigger] q.contains(c) ==> !d(c).subset_of(s), s2.contains(c),
    ensures s.contains(c),
    decreases c,
{
    if !s.contains(c) {
        assert(q.contains(c));
        let x = choose|x: int| d(c).contains(x) && !s.contains(x);
        assert(d(c).contains(x) && !s.contains(x));
        lemma_drain_nothing_at(d, n, s, q, s2, x);
    }
}

// what a failed receive leaves: the same applied changes, and a queue that may have lost some changes
pub open spec fn doc_kept(a0: Automerge, a1: Automerge) -> bool { a_wf(a1) && a_doc(a1) == a_doc(a0) && a_queue(a1).subset_of(a_queue(a0)) }
// the contract of receiving a message: on Ok, the effect is the model's Recv step (with s2 = the new document);
// on Err, only in_flight was cleared in the modelled state, and the document is as in `doc_kept` unless the patch log was
// rejected (nothing is proved about the document then).
pub open spec fn recv_post(a0: Automerge, s0: State, msg: Message, a1: Automerge, s1: State, r: Result<(), AutomergeError>) -> bool {
    let d = a_deps(a0); let n = a_n(a0);
    let p = seen(abs_peer(a0, s0), msg); let m = abs_msg(msg); let s2 = a_doc(a1);
    match r {
        Ok(_) => {
            a_wf(a1) && st_wf(s1, a1) && a_deps(a1) == d && a_n(a1) == n
            && M::bounded(p.queue.union(m.changes), n)
            && M::drain_ok(d, p.doc, p.queue.union(m.changes), s2)
            && (m.changes == ISet::<int>::empty() ==> s2 == p.doc)
            && abs_peer(a1, s1) == M::recv(d, n, p, m, s2)
            && s1.read_only == s0.read_only && (!s0.peer_read_only ==> !s1.peer_read_only)
        }
        Err(e) => abs_state(s1) == M::Peer { in_flight: false, ..seen(abs_state(s0), msg) }
            && s1.read_only == s0.read_only && (!s0.peer_read_only ==> !s1.peer_read_only)
            && (!(e is PatchLogMismatch) ==> st_wf(s1, a1) && doc_kept(a0, a1)),
    }
}

// WHY a message may be refused. `new` are the changes that come in. A receive that fails has one of these reasons:
// - two different changes, applied, waiting or new, have the same actor and the same number;
// - a new change breaks a rule about authors (author_bad, apply.rs);
// - the document is empty and the reader of whole documents refuses the bytes (load_bad, apply.rs).
#[verifier::opaque]
pub open spec fn clash(u: ISet<int>) -> bool {
    exists|x: ChangeHash, y: ChangeHash| x != y && #[trigger] u.contains(rank(x)) && #[trigger] u.contains(rank(y)) && same_seq(x, y)
}
#[verifier::opaque]
pub open spec fn bad_author(a: Automerge, new: ISet<int>) -> bool { exists|c: Change| #[trigger] author_bad(a, c) && new.contains(rank(chash(c))) }
pub open spec fn bad_changes(a: Automerge, new: ISet<int>) -> bool { clash(a_doc(a).union(a_queue(a)).union(new)) || bad_author(a, new) }
#[verifier::opaque]
pub open spec fn bad_load(a: Automerge, new: ISet<int>) -> bool {
    a_doc(a) == ISet::<int>::empty() && a_queue(a) == ISet::<int>::empty() && exists|data: Seq<u8>| #[trigger] load_bad(data) && bytes_set(data) == new
}
pub open spec fn may_refuse(a: Automerge, new: ISet<int>) -> bool { bad_changes(a, new) || bad_load(a, new) }

// What a message carries (`pay`) and what the sender notes as sent (`send`): the same send_set, or, when the whole
// document is sent, the document and its queue (`pay`), of which only the document is noted.
pub open spec fn send_ok(a: Automerge, p: M::Peer, send: ISet<int>, pay: ISet<int>) -> bool {
    (send == M::send_set(a_deps(a), a_n(a), p) && pay == send) || (may_send_all(a, p) && send == a_doc(a) && pay == a_doc(a).union(a_queue(a)))
}
// The whole document is sent only if the peer said that it has nothing, or if some change is to be sent.
pub open spec fn may_send_all(a: Automerge, p: M::Peer) -> bool { p.their_heads == Some(ISet::<int>::empty()) || M::send_set(a_deps(a), a_n(a), p) != ISet::<int>::empty() }
// The contract of generate_sync_message: the step is the model's Gen or GenDoc (see send_ok); `fake` = peer not known to support SYNC_RESET.
pub open spec fn gen_post(a: Automerge, s0: State, s1: State, r: Option<Message>) -> bool {
    st_wf(s1, a) && s1.read_only == s0.read_only && s1.peer_read_only == s0.peer_read_only
    && exists|bloom: ISet<int>, send: ISet<int>, pay: ISet<int>| {
        &&& a_doc(a).difference(M::closure(a_deps(a), a_n(a), vset(s0.shared_heads@))).subset_of(bloom)
        &&& send_ok(a, abs_peer(a, s0), send, pay)
        &&& abs_peer(a, s1) == (#[trigger] M::gen_s(a_deps(a), a_n(a), abs_peer(a, s0), bloom, fake_of(s0), send, pay)).0
        &&& gen_msg_ok(abs_peer(a, s0), r, M::gen_s(a_deps(a), a_n(a), abs_peer(a, s0), bloom, fake_of(s0), send, pay).1)
    }
}

// `did_gen`, `did_recv`: this step was made by a call of generate_sync_message or receive_sync_message. Only those two
// functions can show it, because the bodies are hidden from every other module; so samod's code must really call them.
pub closed spec fn did_gen(a: Automerge, s0: State, s1: State, r: Option<Message>) -> bool { true }
pub closed spec fn did_recv(a0: Automerge, s0: State, m: Message, a1: Automerge, s1: State, r: Result<(), AutomergeError>) -> bool { true }

// =====================================================================================
// generate_sync_message and helpers (copied)
// =====================================================================================
impl Automerge {
    // CHANGE [C18]: `hashes.iter()` -> `&hashes`.
    fn make_bloom_filter(&self, last_sync: Vec<ChangeHash>) -> (r: Have)
        requires a_wf(*self), vset(last_sync@).subset_of(a_doc(*self)), a_small(*self),
        ensures r.last_sync@ == last_sync@, bloom_ok(r.bloom),
            a_doc(*self).difference(M::closure(a_deps(*self), a_n(*self), vset(last_sync@))).subset_of(bloom_set(r.bloom)),
    {
        proof { reveal(a_fields); lemma_a_linear(*self); }
        let hashes = self.change_graph.get_hashes(&last_sync);
        Have {
            bloom: BloomFilter::from_hashes(&hashes),
            last_sync,
        }
    }

    pub fn generate_sync_message(&self, sync_state: &mut State) -> (r: Option<Message>)
        requires a_wf(*self), a_small(*self), a_readable(*self), st_wf(*old(sync_state), *self), gen_frag(*old(sync_state)),
        ensures gen_post(*self, *old(sync_state), *final(sync_state), r), did_gen(*self, *old(sync_state), *final(sync_state), r),
            // the note "forget what you sent me" goes out when needs_reset is cleared for a peer that knows it
            (old(sync_state).needs_reset && !final(sync_state).needs_reset && st_sr(*old(sync_state))) ==> r is Some && msg_sr(r->Some_0),
            // the flag SYNC_RESET is set only when needs_reset and the peer supports it
            (!old(sync_state).needs_reset || !st_sr(*old(sync_state))) ==> out_wf(r),
            out_acc(r),
    {
        let ghost s0 = *sync_state;
        let ghost d = a_deps(*self);
        let ghost n = a_n(*self);
        let ghost p = abs_peer(*self, s0);
        let ghost fake = fake_of(s0);
        proof { lemma_a_graph(*self); }
        let our_heads = self.get_heads();

        // CHANGE [C19]: `vec![]` needs a type; `missing_deps_from(sync_state.their_heads.iter().flatten().copied())`
        // is `missing_deps_from(&sync_state.their_heads)` (see C7).
        let our_need = if sync_state.read_only {
            let v: Vec<ChangeHash> = Vec::new();
            v
        } else {
            self.missing_deps_from(&sync_state.their_heads)
        };

        // CHANGE [C10]: the HashSet `their_heads_set` and `.all(..)` replaced by `all_in_opt`.
        let our_have = if all_in_opt(&our_need, &sync_state.their_heads) {
            vec![self.make_bloom_filter(sync_state.shared_heads.clone())]
        } else {
            Vec::new()
        };
        let ghost bloom = if our_have@.len() > 0 { bloom_set(our_have@[0].bloom) } else { ISet::new(|x: int| true) };
        assert(a_doc(*self).difference(M::closure(d, n, vset(s0.shared_heads@))).subset_of(bloom));
        assert(vset(our_need@) == M::missing(d, n, a_doc(*self), a_queue(*self), abs_opt_set(s0.their_heads)));
        assert(abs_haves(our_have@) =~= (if vset(our_need@).subset_of(abs_opt_set(s0.their_heads)) {
            seq![M::Have { last_sync: vset(s0.shared_heads@), bloom: bloom }] } else { Seq::empty() }));

        // CHANGE [C24]: `if let Some(first_have) = their_have.first().as_ref()` -> length test and index 0;
        // `.all(|hash| self.has_change(hash))` -> `has_all` (C11).
        if let Some(their_have) = &sync_state.their_have {
            if their_have.len() > 0 {
                if !self.has_all(&their_have[0].last_sync) {
                    assert(M::must_reset(p));
                    let ghost oh = M::heads(d, a_doc(*self));
                    let ghost our_heads_s = our_heads@;
                    let rm = Message::reset(our_heads);
                    assert(vset(rm.need@) == ISet::<int>::empty()) by { assert(vset(rm.need@) =~= ISet::<int>::empty()); }
                    assert(vset(rm.have@[0].last_sync@) == ISet::<int>::empty()) by { assert(vset(rm.have@[0].last_sync@) =~= ISet::<int>::empty()); }
                    assert(abs_haves(rm.have@) =~= seq![M::Have { last_sync: ISet::empty(), bloom: ISet::empty() }]);
                    assert(vset(rm.heads@) == oh);
                    let r = Some(rm);
                    let ghost send0 = M::send_set(d, n, p);
                    proof { M::lemma_reset_msg(oh); }
                    assert(abs_peer(*self, *sync_state) == M::gen_s(d, n, p, bloom, fake, send0, send0).0);
                    assert(abs_msg(rm) =~= M::reset_msg(oh));
                    assert(gen_msg_ok(p, r, M::gen_s(d, n, p, bloom, fake, send0, send0).1));
                    assert(st_wf(*sync_state, *self));
                    assert((4u8 & 1u8) == 0u8 && (4u8 & 2u8) == 0u8) by (bit_vector);
                    assert(sorted_strict(our_heads_s));
                    assert(haves_ok(rm.have@));
                    assert(out_wf(r));
                    return r;
                }
            }
        }
        assert(!M::must_reset(p)) by {
            if let Some(h) = p.their_have { if h.len() > 0 { assert(h[0].last_sync == vset(s0.their_have->Some_0@[0].last_sync@)); } }
        }

        let message_builder = if sync_state.is_peer_read_only() {
            MessageBuilder::new(Vec::new(), sync_state)
        } else if let Some((their_have, their_need)) = sync_state.their() {
            if sync_state.send_doc() {
                let hashes = self.change_graph.get_hashes(&Vec::new());
                proof { lemma_reach_empty(d, n as nat); assert(vset(Seq::<ChangeHash>::empty()) =~= ISet::<int>::empty()); assert(vset(hashes@) =~= a_doc(*self)); assert(vset(sync_state.their_heads->Some_0@) =~= ISet::<int>::empty()); assert(may_send_all(*self, p)); }
                MessageBuilder::new_v2(self.save(), hashes)
            } else {
                let all_hashes = self
                    .get_hashes_to_send(their_have, their_need)
                    .expect("Should have only used hashes that are in the document");
                proof { lemma_hts_subset(d, n, a_doc(*self), abs_haves(their_have@), vset(their_need@)); }
                // CHANGE [C13]: filter/collect replaced by `filter_unsent`.
                let hashes: Vec<_> = filter_unsent(all_hashes, &sync_state.sent_hashes);
                proof { assert(vset(hashes@) == M::send_set(d, n, p)); if hashes@.len() > 0 { assert(vset(hashes@).contains(rank(hashes@[0]))); assert(may_send_all(*self, p)); } }
                if hashes.len() > self.change_graph.len() / 3 && sync_state.supports_v2_messages() {
                    let all_hashes = self.change_graph.get_hashes(&Vec::new());
                    proof { lemma_reach_empty(d, n as nat); assert(vset(Seq::<ChangeHash>::empty()) =~= ISet::<int>::empty()); assert(vset(all_hashes@) =~= a_doc(*self)); }
                    MessageBuilder::new_v2(self.save(), all_hashes)
                } else {
                    // CHANGE [C20]: `.ok()?` -> match (the Err arm is excluded by T9).
                    let changes = match self.get_changes_by_hashes(&hashes) { Ok(c) => c, Err(_) => return None };
                    MessageBuilder::new(changes, sync_state)
                }
            }
        } else {
            MessageBuilder::new(Vec::new(), sync_state)
        };
        // Path by path: the builder holds send_set (ordinary branch) or the whole document (send_doc / one-third rule).
        let ghost send = vset(mb_hashes(message_builder));
        let ghost pay = mb_cset(message_builder);
        proof { lemma_reach_empty(d, n as nat); }
        assert((send == M::send_set(d, n, p) && pay == send) || (may_send_all(*self, p) && send == a_doc(*self) && pay == a_doc(*self).union(a_queue(*self))));
        assert(send_ok(*self, p, send, pay));
        // chunks without a change only come from saving a document without changes, and then `our_heads` is empty
        assert(chunks_ok(ChunkList(message_builder.changes)) || our_heads@.len() == 0) by {
            if pay == a_doc(*self).union(a_queue(*self)) && pay == ISet::<int>::empty() && our_heads@.len() > 0 {
                assert(vset(our_heads@).contains(rank(our_heads@[0])));
            }
        }

        let heads_unchanged = vec_eq(&sync_state.last_sent_heads, &our_heads);
        proof {
            if heads_unchanged { assert(vset(s0.last_sent_heads@) == vset(our_heads@)); }
            else if vset(s0.last_sent_heads@) == vset(our_heads@) { lemma_sorted_eq(s0.last_sent_heads@, our_heads@); }
        }

        // CHANGE [C23]: `their_heads.as_ref() == Some(&our_heads)` -> match.
        let heads_equal = match &sync_state.their_heads { Some(h) => vec_eq(h, &our_heads), None => false };
        proof {
            if let Some(h) = s0.their_heads {
                if vset(h@) == vset(our_heads@) { lemma_sorted_eq(h@, our_heads@); }
                assert(heads_equal == (h@ == our_heads@));
                if h@ == our_heads@ { assert(vset(h@) == vset(our_heads@)); }
            }
            assert(heads_equal == (p.their_heads == Some(M::heads(d, a_doc(*self)))));
        }
        let ghost empty_b = (mb_hashes(message_builder).len() == 0);
        assert(empty_b == (send == ISet::<int>::empty())) by {
            if send == ISet::<int>::empty() {
                if mb_hashes(message_builder).len() > 0 { assert(vset(mb_hashes(message_builder)).contains(rank(mb_hashes(message_builder)[0]))); }
            } else { if mb_hashes(message_builder).len() == 0 { assert(vset(mb_hashes(message_builder)) =~= ISet::<int>::empty()); } }
        }

        if heads_unchanged && sync_state.have_responded {
            if (heads_equal || sync_state.read_only) && message_builder.is_empty() {
                assert(M::gen_s(d, n, p, bloom, fake, send, pay).1 is None);
                return None;
            }
            if sync_state.in_flight {
                assert(M::gen_s(d, n, p, bloom, fake, send, pay).1 is None);
                return None;
            }
        }

        sync_state.have_responded = true;
        // CHANGE [C21]: `clone_from(&x)` -> `= x.clone()`.
        sync_state.last_sent_heads = our_heads.clone();
        extend_hashes(&mut sync_state.sent_hashes, message_builder.hashes());

        let mut flags = MessageFlags::new();
        flags.set(MessageFlags::SUPPORTS_SYNC_RESET);
        assert((0u8 | 4u8) == 4u8) by (bit_vector);
        if sync_state.read_only {
            flags.set(MessageFlags::READ_ONLY);
        }
        assert(flags.0 == 4u8);

        let heads_to_send = if sync_state.needs_reset {
            sync_state.needs_reset = false;
            if sync_state.peer_supports_sync_reset() {
                flags.set(MessageFlags::SYNC_RESET);
                our_heads.clone()
            } else {
                Vec::new()
            }
        } else {
            our_heads.clone()
        };
        assert((4u8 & 1u8) == 0u8 && (4u8 & 2u8) == 0u8) by (bit_vector);
        assert((!s0.needs_reset || !st_sr(s0)) ==> flags.0 == 4u8);
        assert(sorted_strict(heads_to_send@)) by { assert(sorted_strict(our_heads@)); assert(heads_to_send@.len() == 0 || heads_to_send@ == our_heads@); }

        let sync_message = message_builder
            .heads(heads_to_send)
            .have(our_have)
            .need(our_need)
            .flags(Some(flags))
            .build();

        sync_state.in_flight = true;
        assert(opt_set_eq(s0.their_heads));
        assert(vset(Seq::<ChangeHash>::empty()) =~= ISet::<int>::empty());
        assert(abs_peer(*self, *sync_state) =~= M::gen_s(d, n, p, bloom, fake, send, pay).0);
        assert(abs_msg(sync_message) =~= M::gen_s(d, n, p, bloom, fake, send, pay).1->Some_0);
        assert(sorted_strict(sync_message.heads@));
        assert((!s0.needs_reset || !st_sr(s0)) ==> out_wf(Some(sync_message)));
        assert(((4u8 | 1u8) & 2u8) == 0u8) by (bit_vector);
        assert(flags.0 == 4u8 || flags.0 == (4u8 | 1u8));
        assert(out_acc(Some(sync_message)));
        assert((5u8 & 1u8) != 0u8 && (4u8 | 1u8) == 5u8) by (bit_vector);
        Some(sync_message)
    }

}


// =====================================================================================
// receive_sync_message (copied)
// =====================================================================================
impl Automerge {
    pub fn receive_sync_message(
        &mut self,
        sync_state: &mut State,
        message: Message,
    ) -> (r: Result<(), AutomergeError>)
        requires a_wf(*old(self)), st_wf(*old(sync_state), *old(self)), msg_acc(message, *old(self)), a_fits(*old(self), message), !old(sync_state).read_only,
        ensures recv_post(*old(self), *old(sync_state), message, *final(self), *final(sync_state), r),
            !(r is Err && r->Err_0 is PatchLogMismatch), r is Err ==> may_refuse(*old(self), chunk_set(message.changes)),
            did_recv(*old(self), *old(sync_state), message, *final(self), *final(sync_state), r),
    {
        let mut patch_log = PatchLog::inactive();
        self.receive_sync_message_inner(sync_state, message, &mut patch_log)
    }

    pub(crate) fn receive_sync_message_inner(
        &mut self,
        sync_state: &mut State,
        message: Message,
        patch_log: &mut PatchLog,
    ) -> (r: Result<(), AutomergeError>)
        requires a_wf(*old(self)), st_wf(*old(sync_state), *old(self)), msg_acc(message, *old(self)), a_fits(*old(self), message), !old(sync_state).read_only,
        ensures recv_post(*old(self), *old(sync_state), message, *final(self), *final(sync_state), r),
            r is Err && r->Err_0 is PatchLogMismatch ==> !old(patch_log).own, r is Err ==> !old(patch_log).own || may_refuse(*old(self), chunk_set(message.changes)),
    {
        let ghost a0 = *self;
        let ghost s0 = *sync_state;
        let ghost msg0 = message;
        let ghost d = a_deps(a0);
        let ghost n = a_n(a0);
        sync_state.in_flight = false;
        let before_heads = self.get_heads();

        let Message {
            heads: message_heads,
            changes: message_changes,
            need: message_need,
            have: message_have,
            flags: message_flags,
            ..
        } = message;

        if let Some(flags) = message_flags {
            let mut caps = vec![Capability::MessageV2];
            if flags.contains(MessageFlags::SUPPORTS_SYNC_RESET) {
                caps.push(Capability::SyncReset);
            }
            sync_state.their_capabilities = Some(caps);

            if flags.contains(MessageFlags::SYNC_RESET) {
                sync_state.sent_hashes.clear();
            }
            sync_state.peer_read_only = flags.contains(MessageFlags::READ_ONLY);
        }
        proof {
            assert(msg_sr(msg0) ==> bset(sync_state.sent_hashes) =~= ISet::<int>::empty());
            assert(abs_state(*sync_state) == M::Peer { in_flight: false, ..seen(abs_state(s0), msg0) });
        }

        let changes_is_empty = message_changes.is_empty();
        if !changes_is_empty && !sync_state.read_only {
            // CHANGE [C26]: `?` -> match.
            match self.load_incremental_log_patches(&message_changes.join(), patch_log) {
                Ok(_) => {}
                Err(e) => return Err(e),
            }
            // CHANGE [C8]: advance_heads takes Vecs.
            sync_state.shared_heads = advance_heads(
                &before_heads,
                &self.get_heads(),
                &sync_state.shared_heads,
            );
        }
        let ghost sent_before = sync_state.sent_hashes;
        let ghost sh_mid = sync_state.shared_heads;

        // CHANGE [C26]: `?` -> match; `&message_heads` -> `message_heads.as_slice()`.
        match self.filter_changes(message_heads.as_slice(), &mut sync_state.sent_hashes) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }

        // CHANGE [C25]: `==` on Vec -> vec_eq. CHANGE [C21]: clone_from -> `= x.clone()`.
        if changes_is_empty && vec_eq(&message_heads, &before_heads) {
            sync_state.last_sent_heads = message_heads.clone();
        }

        // CHANGE [C12]: filter/collect replaced by `known_heads` (verified helper).
        let known_heads = self.known_heads(&message_heads);
        if known_heads.len() == message_heads.len() {
            sync_state.shared_heads = message_heads.clone();
            // If the remote peer has lost all its data, reset our state to perform a full resync
            if message_heads.is_empty() {
                // CHANGE [C27]: Default::default() -> Vec::new() / BTreeSet::new()
                sync_state.last_sent_heads = Vec::new();
                sync_state.sent_hashes = BTreeSet::new();
            }
        } else {
            // CHANGE [C9]: itertools chain/unique/sorted -> union_sorted (proved).
            sync_state.shared_heads = union_sorted(&sync_state.shared_heads, &known_heads);
        }

        sync_state.their_have = Some(message_have);
        sync_state.their_heads = Some(message_heads);
        sync_state.their_need = Some(message_need);

        proof {
            let p = seen(abs_peer(a0, s0), msg0);
            let m = abs_msg(msg0);
            let s2 = a_doc(*self);
            // chunks without any change: the document is unchanged, and by msg_chunks_ok the peer's heads are empty
            if m.changes == ISet::<int>::empty() && !changes_is_empty {
                assert(p.queue.union(m.changes) =~= p.queue);
                lemma_drain_nothing(d, n, p.doc, p.queue, s2);
                assert(msg0.heads@.len() == 0);
                assert(m.heads =~= ISet::<int>::empty());
            }
            assert(vset(before_heads@) == M::heads(d, p.doc));
            // the heads vectors are strictly sorted, so Vec equality is set equality
            if vset(msg0.heads@) == vset(before_heads@) { lemma_sorted_eq(msg0.heads@, before_heads@); }
            assert(vset(Seq::<ChangeHash>::empty()) =~= ISet::<int>::empty());
            let q = M::recv(d, n, p, m, s2); let o = abs_peer(*self, *sync_state);
            let known = m.heads.intersect(s2);
            assert(known == vset(known_heads@));
            let all_known = (known_heads@.len() == msg0.heads@.len());
            assert(all_known == (known == m.heads)) by {
                if known == m.heads { assert(m.heads.subset_of(s2)) by { assert forall|x: int| m.heads.contains(x) implies s2.contains(x) by { assert(known.contains(x)); } } }
                if m.heads.subset_of(s2) { assert(known =~= m.heads); }
            }
            assert((msg0.heads@.len() == 0) == (m.heads == ISet::<int>::empty())) by {
                if msg0.heads@.len() > 0 { assert(m.heads.contains(rank(msg0.heads@[0]))); }
                if m.heads == ISet::<int>::empty() && msg0.heads@.len() > 0 { assert(false); }
                if msg0.heads@.len() == 0 { assert(m.heads =~= ISet::<int>::empty()); }
            }
            if all_known { assert(o.shared_heads == q.shared_heads); }
            else { assert(o.shared_heads == q.shared_heads); }
            assert(o.doc == q.doc);
            assert(o.queue == q.queue);
            assert(o.their_heads == q.their_heads);
            assert(o.their_have =~= q.their_have);
            assert(o.their_need == q.their_need);
            assert(o.in_flight == q.in_flight);
            assert(o.have_responded == q.have_responded);
            assert(o.needs_reset == q.needs_reset);
            assert(o.sent_hashes == q.sent_hashes);
            assert(o.last_sent_heads == q.last_sent_heads);
            assert(o.shared_heads == q.shared_heads);
            assert(o =~= q);
        }
        Ok(())
    }
}

} // verus!
