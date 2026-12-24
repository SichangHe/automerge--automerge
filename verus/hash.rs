// Shared by all conformance files: the real 32-byte change hash, its order, and the numbering that links hashes to
// the model's int changes. Also the opaque `Change` and what is trusted about it.
//
// The model numbers changes so that dependencies have smaller numbers. Real hashes have no such order. `rank` is some
// one-to-one numbering of all 32-byte hashes with 0 <= rank < N(), and one where dependencies get smaller numbers if any
// exists. So the assumption `M::wf(gdeps(), N())` says exactly that dependencies have no cycle (lemma_wf_is_acyclic).
// The byte order `hlt` (derived Ord) is separate from `rank`.
use vstd::prelude::*;
use vstd::arithmetic::power::*;
use vstd::std_specs::cmp::{OrdSpec, OrdSpecImpl, PartialOrdSpec, PartialOrdSpecImpl, PartialEqSpec, PartialEqSpecImpl};
use core::cmp::Ordering;
use std::collections::{BTreeSet, HashMap, HashSet};
use crate::model as M;

verus! {

// CHANGE [H1]: the derives PartialEq, Ord, PartialOrd and Hash are written out by hand (== is byte equality, order is `hash_lt`).
#[derive(Eq, Clone, Copy)]
pub struct ChangeHash(pub [u8; 32]);
impl PartialEqSpecImpl for ChangeHash {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}
impl PartialEq for ChangeHash { fn eq(&self, other: &Self) -> bool { hash_eq(self, other) } }

// ---- numbering
pub open spec fn enc(s: Seq<u8>) -> int decreases s.len() {
    if s.len() == 0 { 0 } else { enc(s.drop_last()) * 256 + s.last() as int }
}
pub open spec fn N() -> int { pow(256, 32) }
pub open spec fn numbering(f: spec_fn(ChangeHash) -> int) -> bool {
    &&& forall|a: ChangeHash, b: ChangeHash| #![trigger f(a), f(b)] f(a) == f(b) ==> a == b
    &&& forall|a: ChangeHash| #![trigger f(a)] 0 <= f(a) < N()
}
// every dependency gets a smaller number than the change that needs it
pub open spec fn respects(f: spec_fn(ChangeHash) -> int) -> bool {
    forall|h: ChangeHash, d: ChangeHash| #[trigger] hdeps(h).contains(d) ==> f(d) < f(h)
}
// a numbering that respects dependencies if there is one (that is: if no change depends on itself, however indirectly)
pub open spec fn acyclic() -> bool { exists|f: spec_fn(ChangeHash) -> int| #[trigger] numbering(f) && respects(f) }
pub closed spec fn rank(h: ChangeHash) -> int {
    if acyclic() { (choose|f: spec_fn(ChangeHash) -> int| #[trigger] numbering(f) && respects(f))(h) }
    else { (choose|f: spec_fn(ChangeHash) -> int| numbering(f))(h) }
}

proof fn lemma_enc_bound(s: Seq<u8>) ensures 0 <= enc(s) < pow(256, s.len()) decreases s.len() {
    if s.len() == 0 { lemma_pow0(256); } else {
        lemma_enc_bound(s.drop_last());
        lemma_pow_adds(256, (s.len() - 1) as nat, 1); lemma_pow1(256);
    }
}
proof fn lemma_enc_inj(a: Seq<u8>, b: Seq<u8>) requires a.len() == b.len(), enc(a) == enc(b) ensures a == b decreases a.len() {
    if a.len() == 0 { assert(a =~= b); } else {
        assert(enc(a.drop_last()) == enc(b.drop_last()) && a.last() == b.last()) by (nonlinear_arith)
            requires enc(a.drop_last()) * 256 + a.last() as int == enc(b.drop_last()) * 256 + b.last() as int;
        lemma_enc_inj(a.drop_last(), b.drop_last());
        assert(a =~= a.drop_last().push(a.last())); assert(b =~= b.drop_last().push(b.last()));
    }
}
pub broadcast proof fn lemma_rank_bound(a: ChangeHash) ensures 0 <= #[trigger] rank(a) < N() { lemma_rank(); }
pub broadcast proof fn lemma_rank_inj(a: ChangeHash, b: ChangeHash)
    ensures #![trigger rank(a), rank(b)] rank(a) == rank(b) ==> a == b { lemma_rank(); }
pub proof fn lemma_rank() ensures numbering(|h: ChangeHash| rank(h)) {
    let f = |h: ChangeHash| enc(h.0@);
    assert(numbering(f)) by {
        assert forall|a: ChangeHash, b: ChangeHash| #![trigger f(a), f(b)] f(a) == f(b) implies a == b by {
            lemma_enc_inj(a.0@, b.0@); assert(a.0 =~= b.0);
        }
        assert forall|a: ChangeHash| #![trigger f(a)] 0 <= f(a) < N() by { lemma_enc_bound(a.0@); }
    }
    let g = if acyclic() { choose|f: spec_fn(ChangeHash) -> int| #[trigger] numbering(f) && respects(f) } else { choose|f: spec_fn(ChangeHash) -> int| numbering(f) };
    assert(numbering(g));
    assert forall|a: ChangeHash, b: ChangeHash| #![trigger rank(a), rank(b)] rank(a) == rank(b) implies a == b by { assert(g(a) == g(b)); }
    assert forall|a: ChangeHash| 0 <= #[trigger] rank(a) < N() by { assert(0 <= g(a) < N()); }
}

// ---- sets of model changes
// the model changes for the hashes in a sequence (replaces model::vset, which is over u64)
pub open spec fn vset(v: Seq<ChangeHash>) -> ISet<int> { ISet::new(|x: int| exists|i: int| 0 <= i < v.len() && rank(#[trigger] v[i]) == x) }
// the model changes for a set of hashes
pub open spec fn rset(s: Set<ChangeHash>) -> ISet<int> { ISet::new(|x: int| exists|h: ChangeHash| #[trigger] s.contains(h) && rank(h) == x) }
pub broadcast proof fn lemma_vset_has(v: Seq<ChangeHash>, h: ChangeHash)
    ensures #[trigger] vset(v).contains(rank(h)) == v.contains(h)
{
    broadcast use lemma_rank_inj;
    if v.contains(h) { let i = choose|i: int| 0 <= i < v.len() && v[i] == h; assert(rank(v[i]) == rank(h)); }
}
pub broadcast proof fn lemma_rset_has(s: Set<ChangeHash>, h: ChangeHash)
    ensures #[trigger] rset(s).contains(rank(h)) == s.contains(h)
{ broadcast use lemma_rank_inj; }
pub proof fn lemma_vset_push(s: Seq<ChangeHash>, x: ChangeHash) ensures vset(s.push(x)) == vset(s).insert(rank(x)) {
    assert forall|y: int| vset(s).insert(rank(x)).contains(y) implies vset(s.push(x)).contains(y) by {
        if y == rank(x) { assert(rank(s.push(x)[s.len() as int]) == y); }
        else { let k = choose|k: int| 0 <= k < s.len() && rank(#[trigger] s[k]) == y; assert(rank(s.push(x)[k]) == y); }
    }
    assert forall|y: int| vset(s.push(x)).contains(y) implies vset(s).insert(rank(x)).contains(y) by {
        let k = choose|k: int| 0 <= k < s.push(x).len() && rank(#[trigger] s.push(x)[k]) == y;
        if k < s.len() { assert(rank(s[k]) == y); }
    }
    assert(vset(s.push(x)) =~= vset(s).insert(rank(x)));
}

// ---- dependencies: the hash of a change fixes its content, so its dependency list is a function of the hash
pub uninterp spec fn hdeps(h: ChangeHash) -> Seq<ChangeHash>;
pub open spec fn gdeps() -> M::Deps {
    |c: int| ISet::new(|x: int| exists|h: ChangeHash| rank(h) == c && #[trigger] vset(hdeps(h)).contains(x))
}
pub broadcast proof fn lemma_gdeps(h: ChangeHash) ensures #[trigger] gdeps()(rank(h)) == vset(hdeps(h)) {
    broadcast use lemma_rank_inj;
    assert(gdeps()(rank(h)) =~= vset(hdeps(h)));
}

// The assumption `M::wf(gdeps(), N())` made by every theorem says exactly that dependencies have no cycle.
pub proof fn lemma_wf_is_acyclic() ensures M::wf(gdeps(), N()) <==> acyclic() {
    broadcast use {lemma_rank_bound, lemma_gdeps};
    let r = |h: ChangeHash| rank(h);
    lemma_rank();
    if acyclic() {
        let g = choose|f: spec_fn(ChangeHash) -> int| #[trigger] numbering(f) && respects(f);
        assert forall|c: int, x: int| #[trigger] gdeps()(c).contains(x) implies 0 <= x && x < c by {
            let h = choose|h: ChangeHash| rank(h) == c && #[trigger] vset(hdeps(h)).contains(x);
            let i = choose|i: int| 0 <= i < hdeps(h).len() && rank(#[trigger] hdeps(h)[i]) == x;
            assert(hdeps(h).contains(hdeps(h)[i]));
            assert(g(hdeps(h)[i]) < g(h));
        }
    }
    if M::wf(gdeps(), N()) {
        assert forall|h: ChangeHash, d: ChangeHash| #[trigger] hdeps(h).contains(d) implies r(d) < r(h) by {
            lemma_vset_has(hdeps(h), d);
            assert(gdeps()(rank(h)).contains(rank(d)));
        }
        assert(numbering(r) && respects(r));
    }
}

// ---- the change. CHANGE [H2]: the real `Change` wraps a parsed `StoredChange`; here only the fields these proofs use.
pub struct ActorId(pub Vec<u8>);
pub struct Change { pub hash: ChangeHash, pub actor: ActorId, pub dependencies: Vec<ChangeHash>, pub seq: u64, pub bytes: Vec<u8> }
pub open spec fn chash(c: Change) -> ChangeHash { c.hash }
// The actor that made a change and the change's position (1, 2, ...) among that actor's changes. Both are part of the
// hashed content, so they are functions of the hash.
pub uninterp spec fn hactor(h: ChangeHash) -> Seq<u8>;
pub uninterp spec fn hseq(h: ChangeHash) -> u64;
// A CHANGE IS CHAINED: its number is 1, or it depends (perhaps through others) on its actor's previous change. Honest
// actors always write such changes, because a new change depends on everything its author has. add_change and get_hashes
// are proved under this condition.
pub open spec fn chain_ok(h: ChangeHash) -> bool {
    hseq(h) >= 1 && (hseq(h) > 1 ==> exists|p: ChangeHash| #[trigger] hactor(p) == hactor(h) && hseq(p) == hseq(h) - 1 && M::closure(gdeps(), N(), vset(hdeps(h))).contains(rank(p)))
}
#[verifier::opaque]
pub open spec fn chained(s: ISet<int>) -> bool { forall|h: ChangeHash| #[trigger] s.contains(rank(h)) ==> chain_ok(h) }
// Actors are linear: of two changes by one actor in the document, the later one depends on the earlier one. This follows
// if every change in the document is chained (graph.rs, lemma_linear).
#[verifier::opaque]
pub open spec fn actors_linear(doc: ISet<int>) -> bool {
    forall|x: ChangeHash, y: ChangeHash| #![trigger rank(x), rank(y)]
        doc.contains(rank(x)) && doc.contains(rank(y)) && hactor(x) == hactor(y) && hseq(x) < hseq(y)
            ==> M::closure(gdeps(), N(), ISet::empty().insert(rank(y))).contains(rank(x))
}
// `bytes` is the encoding of a change with hash `h` (a complete, valid change chunk)
pub uninterp spec fn encodes(bytes: Seq<u8>, h: ChangeHash) -> bool;
// What holds of every change the library itself builds or parses [K1]: its hash fixes its dependencies, actor and number (no
// two changes with the same SHA-256 hash), and its raw bytes are its encoding. Assumed where a `Change` is made.
pub open spec fn change_ok(c: Change) -> bool { c.dependencies@ == hdeps(c.hash) && c.seq == hseq(c.hash) && c.actor.0@ == hactor(c.hash) && encodes(c.bytes@, c.hash) }
impl Change {
    pub fn hash(&self) -> (r: ChangeHash) ensures r == chash(*self), { self.hash }
    pub fn deps(&self) -> (r: &[ChangeHash]) ensures r@ == self.dependencies@, { self.dependencies.as_slice() }
    pub fn actor_id(&self) -> (r: &ActorId) ensures *r == self.actor, { &self.actor }
    pub fn seq(&self) -> (r: u64) ensures r == self.seq, { self.seq }
    pub fn raw_bytes(&self) -> (r: &[u8]) ensures r@ == self.bytes@, { self.bytes.as_slice() }
}

// ---- order: lexicographic on the bytes, as the derived Ord
pub open spec fn lt_from(a: Seq<u8>, b: Seq<u8>, i: int) -> bool decreases 32 - i {
    if i < 0 || i >= 32 { false } else { a[i] < b[i] || (a[i] == b[i] && lt_from(a, b, i + 1)) }
}
pub open spec fn hlt(a: ChangeHash, b: ChangeHash) -> bool { lt_from(a.0@, b.0@, 0) }
pub open spec fn sorted_strict(v: Seq<ChangeHash>) -> bool { forall|i: int, j: int| 0 <= i < j < v.len() ==> hlt(#[trigger] v[i], #[trigger] v[j]) }

proof fn lemma_lt_from(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, i: int)
    requires 0 <= i <= 32,
    ensures !lt_from(a, a, i), lt_from(a, b, i) && lt_from(b, c, i) ==> lt_from(a, c, i),
        lt_from(a, b, i) || lt_from(b, a, i) || forall|k: int| i <= k < 32 ==> a[k] == b[k],
    decreases 32 - i
{
    if i < 32 {
        lemma_lt_from(a, b, c, i + 1);
        if a[i] == b[i] && !lt_from(a, b, i + 1) && !lt_from(b, a, i + 1) {
            assert forall|k: int| i <= k < 32 implies a[k] == b[k] by { if k > i { } }
        }
    }
}
pub broadcast proof fn lemma_hlt_irrefl(a: ChangeHash) ensures !#[trigger] hlt(a, a) { lemma_lt_from(a.0@, a.0@, a.0@, 0); }
pub broadcast proof fn lemma_hlt_trans(a: ChangeHash, b: ChangeHash, c: ChangeHash)
    ensures #[trigger] hlt(a, b) && #[trigger] hlt(b, c) ==> hlt(a, c) { lemma_lt_from(a.0@, b.0@, c.0@, 0); }
pub broadcast proof fn lemma_hlt_total(a: ChangeHash, b: ChangeHash) ensures #[trigger] hlt(a, b) || a == b || hlt(b, a) {
    lemma_lt_from(a.0@, b.0@, b.0@, 0);
    if !hlt(a, b) && !hlt(b, a) { assert(a.0 =~= b.0); }
}
pub broadcast group group_hash { lemma_rank_bound, lemma_rank_inj, lemma_vset_has, lemma_rset_has, lemma_gdeps }
pub broadcast group group_hlt { lemma_hlt_irrefl, lemma_hlt_trans, lemma_hlt_total }

pub fn hash_lt(a: &ChangeHash, b: &ChangeHash) -> (r: bool) ensures r == hlt(*a, *b) {
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32, hlt(*a, *b) == lt_from(a.0@, b.0@, i as int),
        decreases 32 - i
    {
        if a.0[i] < b.0[i] { return true; }
        if a.0[i] > b.0[i] { return false; }
        i += 1;
    }
    false
}
// CHANGE [H1]: the original derives PartialOrd and Ord on `ChangeHash([u8; 32])`; the derived order is this one.
impl PartialOrdSpecImpl for ChangeHash {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> { Some(hcmp(*self, *other)) }
}
impl OrdSpecImpl for ChangeHash {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering { hcmp(*self, *other) }
}
fn hash_cmp(a: &ChangeHash, b: &ChangeHash) -> (r: Ordering) ensures r == hcmp(*a, *b) {
    broadcast use group_hlt;
    if hash_lt(a, b) { Ordering::Less } else if hash_eq(a, b) { Ordering::Equal } else { Ordering::Greater }
}
impl PartialOrd for ChangeHash { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(hash_cmp(self, other)) } }
impl Ord for ChangeHash { fn cmp(&self, other: &Self) -> Ordering { hash_cmp(self, other) } }
pub open spec fn hcmp(a: ChangeHash, b: ChangeHash) -> Ordering {
    if hlt(a, b) { Ordering::Less } else if a == b { Ordering::Equal } else { Ordering::Greater }
}
pub broadcast proof fn lemma_obeys_cmp()
    ensures #[trigger] vstd::laws_cmp::obeys_cmp::<ChangeHash>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<ChangeHash>(),
{
    broadcast use group_hlt;
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
}
pub fn hash_eq(a: &ChangeHash, b: &ChangeHash) -> (r: bool) ensures r == (*a == *b) {
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32, forall|k: int| 0 <= k < i ==> a.0[k] == b.0[k],
        decreases 32 - i
    { if a.0[i] != b.0[i] { return false; } i += 1; }
    assert(a.0 =~= b.0);
    true
}
// `==` on ChangeHash is equality of the values (vstd's laws ask for this fact by name).
pub broadcast proof fn lemma_obeys_eq()
    ensures #[trigger] vstd::laws_eq::obeys_concrete_eq::<ChangeHash>(),
{
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(vstd::laws_eq::obeys_concrete_eq);
}
// TRUSTED [K2]: the derived Hash/Eq of ChangeHash behave as a map key (same assumption vstd makes for u64 etc.).
#[verifier::external_body]
pub broadcast proof fn axiom_hash_key() ensures #[trigger] vstd::std_specs::hash::obeys_key_model::<ChangeHash>() { }
// TRUSTED [K3]: a HashSet, HashMap or BTreeSet whose keys have a lawful Hash, Eq and Ord is always in good order inside (vstd's
// `wf`). Up to Verus 0.2026.11.13 vstd itself assumed this in its descriptions of insert, remove, get and contains; newer
// versions ask for it.
#[verifier::external_body]
proof fn axiom_wf_set<K>(m: &HashSet<K>) requires vstd::std_specs::hash::obeys_key_model::<K>() ensures vstd::std_specs::hash::hash_set_wf(m) { }
#[verifier::external_body]
proof fn axiom_wf_map<K, V>(m: &HashMap<K, V>) requires vstd::std_specs::hash::obeys_key_model::<K>() ensures vstd::std_specs::hash::hash_map_wf(m) { }
#[verifier::external_body]
proof fn axiom_wf_bset<K: Ord>(m: &BTreeSet<K>) requires vstd::laws_cmp::obeys_cmp::<K>() ensures vstd::std_specs::btree::btree_set_wf(m) { }
pub broadcast proof fn lemma_inv_set<K: Eq + std::hash::Hash>(m: &HashSet<K>)
    requires vstd::std_specs::hash::obeys_key_model::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
    ensures #[trigger] vstd::std_specs::hash::hash_set_inv(m) { reveal(vstd::laws_eq::obeys_concrete_eq); axiom_wf_set(m); }
pub broadcast proof fn lemma_inv_map<K: Eq + std::hash::Hash, V>(m: &HashMap<K, V>)
    requires vstd::std_specs::hash::obeys_key_model::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
    ensures #[trigger] vstd::std_specs::hash::hash_map_inv(m) { reveal(vstd::laws_eq::obeys_concrete_eq); axiom_wf_map(m); }
pub broadcast proof fn lemma_inv_bset<K: Ord>(m: &BTreeSet<K>)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
    ensures #[trigger] vstd::std_specs::btree::btree_set_inv(m) { axiom_wf_bset(m); }
pub broadcast group group_wf { lemma_inv_set, lemma_inv_map, lemma_inv_bset }
} // verus!

impl std::hash::Hash for ChangeHash {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { self.0.hash(state) }
}
