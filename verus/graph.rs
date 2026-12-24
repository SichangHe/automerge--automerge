// ChangeGraph (change_graph.rs) and SeqClock (clock.rs), copied and proved: the parts the sync code uses.
//
// The graph stores changes as nodes 0, 1, 2, ... in the order they were added. `clk` says what a clock means: for each
// actor, the largest `seq` among a given set of nodes. The whole point is get_hashes: it answers "which changes are not
// ancestors of these heads" by comparing sequence numbers with a clock instead of walking the graph. That is right only
// if actors are linear (hash.rs, actors_linear); without that it can leave changes out.
//
// CHANGE [G1]: `NodeIdx(u32)` and `EdgeIdx(NonZeroU32)` are plain u32 indices; `NonZeroU32` in clocks is a u32 that the
//   invariant keeps nonzero; `ActorIndexed<T>` is `Vec<T>`; actor indices are usize.
// CHANGE [G2]: fields the sync code does not read are dropped (max_ops, num_ops, timestamps, messages, extra bytes,
//   fragments and their memo), with the code that writes them. `fragment_top` is kept for its length only.
// CHANGE [G3]: iterators and closures become loops; functions that return an iterator return a Vec.
// CHANGE [G4]: a `BTreeSet<NodeIdx>` used as a work list is a strictly sorted Vec (vstd has no spec for `pop_last`).
use vstd::prelude::*;
use std::collections::{BTreeSet, HashMap};
use crate::model as M;
use crate::hash::*;
use crate::conform::*;

verus! {
broadcast use {vstd::std_specs::hash::group_hash_axioms, group_hash, group_hlt, axiom_hash_key, lemma_obeys_cmp};

pub type NodeIdx = u32;
pub const CACHE_STEP: u32 = 16;

pub struct Edge { pub target: NodeIdx, pub next: Option<u32> }
pub struct SeqClock(pub Vec<Option<u32>>);
pub struct MissingDep(pub ChangeHash);

pub struct ChangeGraph {
    pub edges: Vec<Edge>,
    pub hashes: Vec<ChangeHash>,
    pub actors: Vec<usize>,
    pub parents: Vec<Option<u32>>,
    pub seq: Vec<u32>,
    pub heads: BTreeSet<ChangeHash>,
    pub nodes_by_hash: HashMap<ChangeHash, NodeIdx>,
    pub clock_cache: HashMap<NodeIdx, SeqClock>,
    pub seq_index: Vec<Vec<NodeIdx>>,
    pub fragment_top: SeqClock,
    // ghost only: the edges of node i are edges[ends[i] .. ends[i+1]]
    pub ends: Ghost<Seq<int>>,
}

// =====================================================================================
// Meaning
// =====================================================================================
// the parent lists of nodes 0..n
pub type Pars = Seq<Seq<int>>;
// node j is node i or an ancestor of it
pub open spec fn anc(p: Pars, i: int, j: int) -> bool decreases i {
    i == j || exists|k: int| 0 <= k < p[i].len() && 0 <= #[trigger] p[i][k] < i && anc(p, p[i][k], j)
}
pub open spec fn ancs(p: Pars, s: ISet<int>) -> ISet<int> { ISet::new(|j: int| exists|i: int| #[trigger] s.contains(i) && anc(p, i, j)) }
pub open spec fn one(i: int) -> ISet<int> { ISet::empty().insert(i) }
// the nodes in a vector
pub open spec fn vs(v: Seq<u32>) -> ISet<int> { ISet::new(|x: int| exists|k: int| 0 <= k < v.len() && #[trigger] v[k] == x) }
pub open spec fn sorted(v: Seq<u32>) -> bool { forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] < v[j] }

// parents, actor and sequence number of every node; number of actors
pub ghost struct Tb { pub p: Pars, pub a: Seq<usize>, pub s: Seq<u32>, pub na: nat }
pub open spec fn tb(g: ChangeGraph) -> Tb {
    Tb { p: pars(g), a: g.actors@, s: g.seq@, na: g.seq_index@.len() }
}
pub open spec fn par(g: ChangeGraph, i: int) -> Seq<int> {
    Seq::new((g.ends@[i + 1] - g.ends@[i]) as nat, |k: int| g.edges@[g.ends@[i] + k].target as int)
}
pub open spec fn pars(g: ChangeGraph) -> Pars { Seq::new(g.hashes@.len(), |i: int| par(g, i)) }

// the entry for actor `a`, 0 if none
pub open spec fn val(c: SeqClock, a: int) -> int { match c.0@[a] { None => 0, Some(v) => v as int } }
pub open spec fn ck_ok(c: SeqClock, na: nat) -> bool { c.0@.len() == na && forall|a: int| 0 <= a < na ==> #[trigger] c.0@[a] != Some(0u32) }
// clock `c` holds, for every actor, the largest sequence number among the nodes in `s`
pub open spec fn clk(t: Tb, c: SeqClock, s: ISet<int>) -> bool {
    &&& ck_ok(c, t.na)
    &&& forall|i: int| #[trigger] s.contains(i) ==> 0 <= i < t.p.len() && t.s[i] <= val(c, t.a[i] as int)
    &&& forall|a: int| 0 <= a < t.na && #[trigger] val(c, a) > 0 ==> exists|i: int| #[trigger] s.contains(i) && t.a[i] == a && t.s[i] == val(c, a)
}

// ---- the invariant
// edge lists: each node's edges are one block, linked in order; edges point to earlier nodes
pub open spec fn g_edges(g: ChangeGraph) -> bool {
    let n = g.hashes@.len() as int;
    &&& n <= u32::MAX && g.edges@.len() < u32::MAX && g.actors@.len() == n && g.seq@.len() == n && g.parents@.len() == n
    &&& g.ends@.len() == n + 1 && g.ends@[0] == 0 && g.ends@[n] == g.edges@.len()
    &&& forall|i: int, j: int| 0 <= i <= j <= n ==> 0 <= #[trigger] g.ends@[i] <= #[trigger] g.ends@[j] <= g.edges@.len()
    &&& forall|i: int| 0 <= i < n ==> #[trigger] g.parents@[i] == (if g.ends@[i] == g.ends@[i + 1] { None::<u32> } else { Some(g.ends@[i] as u32) })
    &&& forall|i: int, k: int| 0 <= i < n && g.ends@[i] <= k < g.ends@[i + 1] ==>
        (#[trigger] g.ends@[i], #[trigger] g.edges@[k]).1.target < i
        && g.edges@[k].next == (if k + 1 < g.ends@[i + 1] { Some((k + 1) as u32) } else { None::<u32> })
}
// the hash table is the inverse of `hashes`
pub open spec fn g_hash(g: ChangeGraph) -> bool {
    &&& forall|i: int| 0 <= i < g.hashes@.len() ==> g.nodes_by_hash@.contains_key(#[trigger] g.hashes@[i]) && g.nodes_by_hash@[g.hashes@[i]] == i
    &&& forall|h: ChangeHash| #[trigger] g.nodes_by_hash@.contains_key(h) ==> g.nodes_by_hash@[h] < g.hashes@.len() && g.hashes@[g.nodes_by_hash@[h] as int] == h
}
// the first `k` dependencies of node i are its parents, in order
pub open spec fn g_dep(g: ChangeGraph, i: int, k: int) -> bool {
    let d = hdeps(g.hashes@[i]);
    &&& par(g, i).len() == k && k <= d.len()
    &&& forall|q: int| 0 <= q < k ==> 0 <= #[trigger] par(g, i)[q] < g.hashes@.len() && g.hashes@[par(g, i)[q]] == d[q]
}
// `seq_index[a][s-1]` is the change of actor `a` with number `s`
pub open spec fn g_index(g: ChangeGraph) -> bool {
    let n = g.hashes@.len(); let ix = g.seq_index@;
    &&& forall|i: int| 0 <= i < n ==> #[trigger] g.actors@[i] < ix.len() && 1 <= g.seq@[i] <= ix[g.actors@[i] as int]@.len()
            && ix[g.actors@[i] as int]@[g.seq@[i] - 1] == i
    &&& forall|a: int, k: int| 0 <= a < ix.len() && 0 <= k < ix[a]@.len() ==>
            (#[trigger] ix[a]@[k]) < n && g.actors@[ix[a]@[k] as int] == a && g.seq@[ix[a]@[k] as int] == k + 1
}
// numbers and actors are those of the hashed content
pub open spec fn g_meta(g: ChangeGraph) -> bool {
    let n = g.hashes@.len();
    &&& forall|i: int| 0 <= i < n ==> #[trigger] g.seq@[i] == hseq(g.hashes@[i])
    &&& forall|i: int, j: int| 0 <= i < n && 0 <= j < n ==> (#[trigger] g.actors@[i] == #[trigger] g.actors@[j] <==> hactor(g.hashes@[i]) == hactor(g.hashes@[j]))
}
// a cached clock is the clock of the node's ancestors (itself included)
pub open spec fn g_cache(t: Tb, m: Map<u32, SeqClock>) -> bool {
    forall|k: u32| #[trigger] m.contains_key(k) ==> k < t.p.len() && clk(t, m[k], ancs(t.p, one(k as int)))
}
// `heads` = the stored changes that no stored change depends on
pub open spec fn is_head(hs: Seq<ChangeHash>, h: ChangeHash) -> bool { hs.contains(h) && forall|i: int| 0 <= i < hs.len() ==> !hdeps(#[trigger] hs[i]).contains(h) }
pub open spec fn g_heads(g: ChangeGraph) -> bool { forall|h: ChangeHash| #[trigger] g.heads@.contains(h) <==> is_head(g.hashes@, h) }

pub open spec fn g_inv(g: ChangeGraph) -> bool {
    &&& g_edges(g) && g_hash(g) && g_index(g) && g_meta(g) && g_heads(g)
    &&& forall|i: int| 0 <= i < g.hashes@.len() ==> #[trigger] g_dep(g, i, hdeps(g.hashes@[i]).len() as int)
    &&& g_cache(tb(g), g.clock_cache@) && ck_ok(g.fragment_top, g.seq_index@.len())
}
pub open spec fn cg_doc(g: ChangeGraph) -> ISet<int> { vset(g.hashes@) }   // applied changes
pub open spec fn cg_size(g: ChangeGraph) -> nat { g.hashes@.len() }

// =====================================================================================
// Lemmas about ancestors
// =====================================================================================
// parents come before children
pub open spec fn p_ok(p: Pars) -> bool { forall|i: int, k: int| 0 <= i < p.len() && 0 <= k < p[i].len() ==> 0 <= #[trigger] p[i][k] < i }

proof fn lemma_p_ok(g: ChangeGraph) requires g_edges(g), ensures p_ok(pars(g)), {
    let p = pars(g);
    assert forall|i: int, k: int| 0 <= i < p.len() && 0 <= k < p[i].len() implies 0 <= #[trigger] p[i][k] < i by {
        let e = g.ends@[i] + k;
        assert(p[i][k] == g.edges@[e].target);
        assert((g.ends@[i], g.edges@[e]).1.target < i);
    }
}
// ancestors-or-self of i: i, and those of its parents
proof fn lemma_unfold(p: Pars, i: int) requires p_ok(p), 0 <= i < p.len(),
    ensures ancs(p, one(i)) == ancs(p, pset(p[i])).insert(i),
{
    assert forall|j: int| ancs(p, one(i)).contains(j) <==> ancs(p, pset(p[i])).insert(i).contains(j) by {
        assert(one(i).contains(i));
        if anc(p, i, j) && i != j {
            let k = choose|k: int| 0 <= k < p[i].len() && 0 <= #[trigger] p[i][k] < i && anc(p, p[i][k], j);
            assert(pset(p[i]).contains(p[i][k]));
        }
        if ancs(p, pset(p[i])).contains(j) {
            let q = choose|q: int| #[trigger] pset(p[i]).contains(q) && anc(p, q, j);
            let k = choose|k: int| 0 <= k < p[i].len() && #[trigger] p[i][k] == q;
            assert(anc(p, p[i][k], j));
        }
    }
    assert(ancs(p, one(i)) =~= ancs(p, pset(p[i])).insert(i));
}
pub open spec fn pset(v: Seq<int>) -> ISet<int> { ISet::new(|x: int| exists|k: int| 0 <= k < v.len() && #[trigger] v[k] == x) }
proof fn lemma_ancs_union(p: Pars, a: ISet<int>, b: ISet<int>) ensures ancs(p, a.union(b)) == ancs(p, a).union(ancs(p, b)), {
    assert forall|j: int| ancs(p, a.union(b)).contains(j) <==> ancs(p, a).union(ancs(p, b)).contains(j) by {
        if ancs(p, a).contains(j) { let i = choose|i: int| #[trigger] a.contains(i) && anc(p, i, j); assert(a.union(b).contains(i)); }
        if ancs(p, b).contains(j) { let i = choose|i: int| #[trigger] b.contains(i) && anc(p, i, j); assert(a.union(b).contains(i)); }
    }
    assert(ancs(p, a.union(b)) =~= ancs(p, a).union(ancs(p, b)));
}
// adding a node does not change older nodes' ancestors
proof fn lemma_anc_push(p: Pars, x: Seq<int>, i: int, j: int) requires 0 <= i < p.len(), ensures anc(p.push(x), i, j) == anc(p, i, j), decreases i, {
    let q = p.push(x);
    assert(q[i] == p[i]);
    if anc(p, i, j) && i != j {
        let k = choose|k: int| 0 <= k < p[i].len() && 0 <= #[trigger] p[i][k] < i && anc(p, p[i][k], j);
        lemma_anc_push(p, x, p[i][k], j); assert(anc(q, q[i][k], j));
    }
    if anc(q, i, j) && i != j {
        let k = choose|k: int| 0 <= k < q[i].len() && 0 <= #[trigger] q[i][k] < i && anc(q, q[i][k], j);
        lemma_anc_push(p, x, q[i][k], j); assert(anc(p, p[i][k], j));
    }
}
proof fn lemma_anc_bound(p: Pars, i: int, j: int) requires p_ok(p), 0 <= i < p.len(), anc(p, i, j), ensures 0 <= j <= i, decreases i, {
    if i != j {
        let k = choose|k: int| 0 <= k < p[i].len() && 0 <= #[trigger] p[i][k] < i && anc(p, p[i][k], j);
        lemma_anc_bound(p, p[i][k], j);
    }
}
// a set of nodes that contains the parents of each member contains their ancestors
pub open spec fn pclosed(p: Pars, s: ISet<int>) -> bool {
    forall|i: int, k: int| s.contains(i) && 0 <= i < p.len() && 0 <= k < p[i].len() ==> s.contains(#[trigger] p[i][k])
}
proof fn lemma_pclosed(p: Pars, s: ISet<int>, i: int, j: int) requires pclosed(p, s), p_ok(p), 0 <= i < p.len(), s.contains(i), anc(p, i, j), ensures s.contains(j), decreases i, {
    if i != j {
        let k = choose|k: int| 0 <= k < p[i].len() && 0 <= #[trigger] p[i][k] < i && anc(p, p[i][k], j);
        lemma_pclosed(p, s, p[i][k], j);
    }
}
// nodes and model changes: ancestors in the graph are the model's closure
pub open spec fn hset(g: ChangeGraph, s: ISet<int>) -> ISet<int> { ISet::new(|x: int| exists|i: int| #[trigger] s.contains(i) && 0 <= i < g.hashes@.len() && rank(g.hashes@[i]) == x) }
proof fn lemma_par_dep(g: ChangeGraph, i: int, h: ChangeHash)
    requires g_inv(g), 0 <= i < g.hashes@.len(), hdeps(g.hashes@[i]).contains(h),
    ensures exists|k: int| 0 <= k < pars(g)[i].len() && g.hashes@[#[trigger] pars(g)[i][k]] == h && 0 <= pars(g)[i][k] < i,
{
    let d = hdeps(g.hashes@[i]);
    let k = choose|k: int| 0 <= k < d.len() && d[k] == h;
    assert(g_dep(g, i, d.len() as int));
    lemma_p_ok(g);
    assert(g.hashes@[par(g, i)[k]] == d[k]);
    assert(pars(g)[i][k] == par(g, i)[k]);
}
// a set of model changes closed under dependencies contains the ancestors of each member
proof fn lemma_anc_in_closed(g: ChangeGraph, c: ISet<int>, i: int, j: int)
    requires g_inv(g), M::closed(gdeps(), c), 0 <= i < g.hashes@.len(), c.contains(rank(g.hashes@[i])), anc(pars(g), i, j),
    ensures c.contains(rank(g.hashes@[j])), 0 <= j < g.hashes@.len(),
    decreases i,
{
    if i != j {
        let p = pars(g);
        let k = choose|k: int| 0 <= k < p[i].len() && 0 <= #[trigger] p[i][k] < i && anc(p, p[i][k], j);
        let d = hdeps(g.hashes@[i]);
        assert(g_dep(g, i, d.len() as int));
        assert(p[i][k] == par(g, i)[k]);
        assert(g.hashes@[p[i][k]] == d[k]);
        assert(gdeps()(rank(g.hashes@[i])).contains(rank(d[k])));
        lemma_anc_in_closed(g, c, p[i][k], j);
    }
}
pub proof fn lemma_ancs_closure(g: ChangeGraph, s: ISet<int>)
    requires g_inv(g), M::wf(gdeps(), N()), forall|i: int| #[trigger] s.contains(i) ==> 0 <= i < g.hashes@.len(),
    ensures hset(g, ancs(pars(g), s)) == M::closure(gdeps(), N(), hset(g, s)),
{
    let d = gdeps(); let n = N(); let p = pars(g);
    let c = M::closure(d, n, hset(g, s)); let t = hset(g, ancs(p, s));
    lemma_p_ok(g);
    assert(M::bounded(hset(g, s), n));
    lemma_closure_closed(d, n, hset(g, s));
    assert forall|x: int| t.contains(x) implies c.contains(x) by {
        let j = choose|j: int| #[trigger] ancs(p, s).contains(j) && 0 <= j < g.hashes@.len() && rank(g.hashes@[j]) == x;
        let i = choose|i: int| #[trigger] s.contains(i) && anc(p, i, j);
        assert(hset(g, s).contains(rank(g.hashes@[i])));
        lemma_anc_in_closed(g, c, i, j);
    }
    assert(M::closed(d, t)) by {
        assert forall|x: int, y: int| t.contains(x) && #[trigger] d(x).contains(y) implies t.contains(y) by {
            let j = choose|j: int| #[trigger] ancs(p, s).contains(j) && 0 <= j < g.hashes@.len() && rank(g.hashes@[j]) == x;
            let i = choose|i: int| #[trigger] s.contains(i) && anc(p, i, j);
            let hd = hdeps(g.hashes@[j]);
            assert(vset(hd).contains(y));
            let q = choose|q: int| 0 <= q < hd.len() && rank(#[trigger] hd[q]) == y;
            assert(hd.contains(hd[q]));
            lemma_par_dep(g, j, hd[q]);
            let k = choose|k: int| 0 <= k < p[j].len() && g.hashes@[#[trigger] p[j][k]] == hd[q] && 0 <= p[j][k] < j;
            lemma_anc_step(p, i, j, k);
            assert(ancs(p, s).contains(p[j][k]));
        }
    }
    assert(hset(g, s).subset_of(t)) by {
        assert forall|x: int| hset(g, s).contains(x) implies t.contains(x) by {
            let i = choose|i: int| #[trigger] s.contains(i) && 0 <= i < g.hashes@.len() && rank(g.hashes@[i]) == x;
            assert(anc(p, i, i)); assert(ancs(p, s).contains(i));
        }
    }
    lemma_reach_sub(d, hset(g, s), n as nat, t);
    assert(t =~= c);
}
// a parent of an ancestor is an ancestor
proof fn lemma_anc_step(p: Pars, i: int, j: int, k: int)
    requires p_ok(p), 0 <= i < p.len(), anc(p, i, j), 0 <= j < p.len(), 0 <= k < p[j].len(),
    ensures anc(p, i, p[j][k]),
    decreases i,
{
    if i == j { assert(anc(p, p[i][k], p[j][k])); } else {
        let q = choose|q: int| 0 <= q < p[i].len() && 0 <= #[trigger] p[i][q] < i && anc(p, p[i][q], j);
        lemma_anc_step(p, p[i][q], j, k);
        assert(anc(p, p[i][q], p[j][k]));
    }
}
// the stored changes are closed under dependencies
pub proof fn lemma_g_closed(g: ChangeGraph) requires g_inv(g), ensures M::closed(gdeps(), cg_doc(g)), M::bounded(cg_doc(g), N()), {
    assert forall|x: int, y: int| cg_doc(g).contains(x) && #[trigger] gdeps()(x).contains(y) implies cg_doc(g).contains(y) by {
        let i = choose|i: int| 0 <= i < g.hashes@.len() && rank(#[trigger] g.hashes@[i]) == x;
        let hd = hdeps(g.hashes@[i]);
        let q = choose|q: int| 0 <= q < hd.len() && rank(#[trigger] hd[q]) == y;
        assert(hd.contains(hd[q]));
        lemma_par_dep(g, i, hd[q]);
        let k = choose|k: int| 0 <= k < pars(g)[i].len() && g.hashes@[#[trigger] pars(g)[i][k]] == hd[q] && 0 <= pars(g)[i][k] < i;
        assert(rank(g.hashes@[pars(g)[i][k]]) == y);
    }
}

// =====================================================================================
// Work lists
// =====================================================================================
// insert into a strictly sorted vector unless present (what BTreeSet::insert does to the set)
fn insert_node(v: &mut Vec<u32>, x: u32)
    requires sorted(old(v)@),
    ensures sorted(final(v)@), vs(final(v)@) == vs(old(v)@).insert(x as int),
{
    let mut i = 0;
    while i < v.len() && v[i] < x
        invariant 0 <= i <= v.len(), sorted(v@), *v == *old(v), forall|j: int| 0 <= j < i ==> v@[j] < x,
        decreases v.len() - i
    { i += 1; }
    if i < v.len() && v[i] == x { proof { assert(vs(v@).insert(x as int) =~= vs(v@)); } return; }
    let ghost o = v@;
    v.insert(i, x);
    proof {
        assert(v@ =~= o.insert(i as int, x));
        assert forall|a: int, b: int| 0 <= a < b < v@.len() implies v@[a] < v@[b] by {
            if a > i { assert(v@[a] == o[a - 1] && v@[b] == o[b - 1]); }
            else if a == i { assert(v@[b] == o[b - 1]); assert(o[i as int] <= o[b - 1]); }
            else if b > i { assert(v@[a] == o[a] && v@[b] == o[b - 1]); }
        }
        assert forall|y: int| vs(o).insert(x as int).contains(y) implies vs(v@).contains(y) by {
            if y == x { assert(v@[i as int] == y); }
            else { let k = choose|k: int| 0 <= k < o.len() && #[trigger] o[k] == y; if k < i { assert(v@[k] == y); } else { assert(v@[k + 1] == y); } }
        }
        assert forall|y: int| vs(v@).contains(y) implies vs(o).insert(x as int).contains(y) by {
            let k = choose|k: int| 0 <= k < v@.len() && #[trigger] v@[k] == y;
            if k < i { assert(o[k] == y); } else if k > i { assert(o[k - 1] == y); }
        }
        assert(vs(v@) =~= vs(o).insert(x as int));
    }
}
// the nodes of `v` in increasing order, without duplicates
fn sorted_nodes(v: &Vec<u32>) -> (r: Vec<u32>) ensures sorted(r@), vs(r@) == vs(v@), {
    let mut r: Vec<u32> = Vec::new();
    let mut i = 0;
    proof { assert(vs(r@) =~= vs(v@.take(0))); }
    while i < v.len()
        invariant 0 <= i <= v.len(), sorted(r@), vs(r@) == vs(v@.take(i as int)),
        decreases v.len() - i
    {
        insert_node(&mut r, v[i]);
        proof { lemma_vs_push(v@.take(i as int), v@[i as int]); assert(v@.take(i as int + 1) =~= v@.take(i as int).push(v@[i as int])); }
        i += 1;
    }
    proof { assert(v@.take(i as int) =~= v@); }
    r
}
proof fn lemma_vs_push(s: Seq<u32>, x: u32) ensures vs(s.push(x)) == vs(s).insert(x as int), {
    assert forall|y: int| vs(s).insert(x as int).contains(y) implies vs(s.push(x)).contains(y) by {
        if y == x { assert(s.push(x)[s.len() as int] == y); }
        else { let k = choose|k: int| 0 <= k < s.len() && #[trigger] s[k] == y; assert(s.push(x)[k] == y); }
    }
    assert forall|y: int| vs(s.push(x)).contains(y) implies vs(s).insert(x as int).contains(y) by {
        let k = choose|k: int| 0 <= k < s.push(x).len() && #[trigger] s.push(x)[k] == y;
        if k < s.len() { assert(s[k] == y); }
    }
    assert(vs(s.push(x)) =~= vs(s).insert(x as int));
}

// =====================================================================================
// SeqClock (clock.rs)
// =====================================================================================
pub open spec fn imax(a: int, b: int) -> int { if a < b { b } else { a } }
impl SeqClock {
    pub fn get_for_actor(&self, actor_index: &usize) -> (r: Option<u32>)
        ensures *actor_index < self.0@.len() ==> r == self.0@[*actor_index as int],
    {
        if *actor_index < self.0.len() { self.0[*actor_index] } else { None }
    }
    fn empty_like(&self) -> (r: Self)
        ensures r.0@.len() == self.0@.len(), forall|a: int| 0 <= a < r.0@.len() ==> #[trigger] r.0@[a] == None::<u32>,
    {
        let mut v: Vec<Option<u32>> = Vec::new();
        let mut i = 0;
        while i < self.0.len()
            invariant 0 <= i <= self.0.len(), v@.len() == i, forall|a: int| 0 <= a < i ==> #[trigger] v@[a] == None::<u32>,
            decreases self.0.len() - i
        { v.push(None); i += 1; }
        Self(v)
    }
    fn clone(&self) -> (r: Self)
        ensures r.0@ == self.0@,
    {
        let mut v: Vec<Option<u32>> = Vec::new();
        let mut i = 0;
        while i < self.0.len()
            invariant 0 <= i <= self.0.len(), v@.len() == i, forall|a: int| 0 <= a < i ==> #[trigger] v@[a] == self.0@[a],
            decreases self.0.len() - i
        { v.push(self.0[i]); i += 1; }
        assert(v@ =~= self.0@);
        Self(v)
    }
    pub(crate) fn include(&mut self, actor_idx: usize, data: Option<u32>) -> (r: bool)
        requires ck_ok(*old(self), old(self).0@.len()), actor_idx < old(self).0@.len(), data is Some,
        ensures ck_ok(*final(self), old(self).0@.len()),
            forall|a: int| 0 <= a < old(self).0@.len() ==> #[trigger] val(*final(self), a) == (if a == actor_idx { imax(val(*old(self), a), data->Some_0 as int) } else { val(*old(self), a) }),
    {
        if let Some(data) = data {
            // CHANGE [G5]: `slots[i] = x` through `as_mut_slice` is `Vec::set`; the match guard is an `if`.
            match self.0[actor_idx] {
                None => {
                    self.0.set(actor_idx, non_zero(data));
                    true
                }
                Some(old_data) => {
                    if old_data < data {
                        self.0.set(actor_idx, non_zero(data));
                        true
                    } else {
                        false
                    }
                }
            }
        } else {
            false
        }
    }
    pub(crate) fn merge(a: &mut Self, b: &Self)
        requires ck_ok(*old(a), old(a).0@.len()), ck_ok(*b, old(a).0@.len()),
        ensures ck_ok(*final(a), old(a).0@.len()),
            forall|k: int| 0 <= k < old(a).0@.len() ==> #[trigger] val(*final(a), k) == imax(val(*old(a), k), val(*b, k)),
    {
        let mut i = 0;
        while i < a.0.len()
            invariant 0 <= i <= a.0@.len(), a.0@.len() == old(a).0@.len(), ck_ok(*a, a.0@.len()), ck_ok(*b, a.0@.len()),
                forall|k: int| 0 <= k < i ==> #[trigger] val(*a, k) == imax(val(*old(a), k), val(*b, k)),
                forall|k: int| i <= k < a.0@.len() ==> #[trigger] a.0@[k] == old(a).0@[k],
            decreases a.0@.len() - i
        {
            let ghost o = *a;
            // CHANGE [G5]: `*a < *b` on Option is `opt_lt` (None is smallest).
            if opt_lt(a.0[i], b.0[i]) {
                let x = b.0[i];
                a.0.set(i, x);
            }
            assert forall|k: int| 0 <= k < i + 1 implies #[trigger] val(*a, k) == imax(val(*old(a), k), val(*b, k)) by {
                if k < i { assert(val(o, k) == imax(val(*old(a), k), val(*b, k))); }
            }
            i += 1;
        }
    }
}
// CHANGE [G1]: `NonZeroU32::try_from(data).ok()`
fn non_zero(x: u32) -> (r: Option<u32>) ensures r == (if x == 0 { None } else { Some(x) }), { if x == 0 { None } else { Some(x) } }
fn opt_lt(a: Option<u32>, b: Option<u32>) -> (r: bool)
    ensures r == (match (a, b) { (None, Some(_)) => true, (Some(x), Some(y)) => x < y, _ => false }),
{ match (a, b) { (None, Some(_)) => true, (Some(x), Some(y)) => x < y, _ => false } }

// the clock of a union of node sets
proof fn lemma_clk_join(t: Tb, c: SeqClock, s: ISet<int>, c2: SeqClock, s2: ISet<int>, r: SeqClock)
    requires clk(t, c, s), clk(t, c2, s2), ck_ok(r, t.na), forall|i: int| 0 <= i < t.p.len() ==> #[trigger] t.a[i] < t.na,
        forall|a: int| 0 <= a < t.na ==> #[trigger] val(r, a) == imax(val(c, a), val(c2, a)),
    ensures clk(t, r, s.union(s2)),
{
    let u = s.union(s2);
    assert forall|i: int| #[trigger] u.contains(i) implies 0 <= i < t.p.len() && t.s[i] <= val(r, t.a[i] as int) by {
        if s.contains(i) { assert(t.s[i] <= val(c, t.a[i] as int)); } else { assert(s2.contains(i)); assert(t.s[i] <= val(c2, t.a[i] as int)); }
        assert(t.a[i] < t.na);
        assert(val(r, t.a[i] as int) == imax(val(c, t.a[i] as int), val(c2, t.a[i] as int)));
    }
    assert forall|a: int| 0 <= a < t.na && #[trigger] val(r, a) > 0 implies exists|i: int| #[trigger] u.contains(i) && t.a[i] == a && t.s[i] == val(r, a) by {
        if val(r, a) == val(c, a) { let i = choose|i: int| #[trigger] s.contains(i) && t.a[i] == a && t.s[i] == val(c, a); assert(u.contains(i)); }
        else { let i = choose|i: int| #[trigger] s2.contains(i) && t.a[i] == a && t.s[i] == val(c2, a); assert(u.contains(i)); }
    }
}
proof fn lemma_clk_one(t: Tb, c: SeqClock, s: ISet<int>, i0: int, r: SeqClock)
    requires clk(t, c, s), ck_ok(r, t.na), 0 <= i0 < t.p.len(), forall|i: int| 0 <= i < t.p.len() ==> #[trigger] t.a[i] < t.na,
        forall|a: int| 0 <= a < t.na ==> #[trigger] val(r, a) == (if a == t.a[i0] { imax(val(c, a), t.s[i0] as int) } else { val(c, a) }),
    ensures clk(t, r, s.insert(i0)),
{
    let u = s.insert(i0);
    assert forall|i: int| #[trigger] u.contains(i) implies 0 <= i < t.p.len() && t.s[i] <= val(r, t.a[i] as int) by {
        if s.contains(i) { assert(t.s[i] <= val(c, t.a[i] as int)); assert(t.a[i] < t.na); }
    }
    assert forall|a: int| 0 <= a < t.na && #[trigger] val(r, a) > 0 implies exists|i: int| #[trigger] u.contains(i) && t.a[i] == a && t.s[i] == val(r, a) by {
        if val(r, a) == val(c, a) { let i = choose|i: int| #[trigger] s.contains(i) && t.a[i] == a && t.s[i] == val(c, a); assert(u.contains(i)); }
        else { assert(u.contains(i0)); }
    }
}

// =====================================================================================
// ChangeGraph: reading
// =====================================================================================
// everything except the cache is unchanged
pub open spec fn same_but_cache(a: ChangeGraph, b: ChangeGraph) -> bool {
    &&& a.edges == b.edges && a.hashes == b.hashes && a.actors == b.actors && a.parents == b.parents && a.seq == b.seq && a.heads == b.heads
    &&& a.nodes_by_hash == b.nodes_by_hash && a.seq_index == b.seq_index && a.fragment_top == b.fragment_top && a.ends == b.ends
}
pub open spec fn known(g: ChangeGraph, hs: Seq<ChangeHash>) -> ISet<int> { ISet::new(|i: int| 0 <= i < g.hashes@.len() && hs.contains(g.hashes@[i])) }
// the node set the clock must cover, cut into the part already counted and the part still to visit
pub open spec fn progress(t: Tb, c: SeqClock, todo: Seq<u32>, goal: ISet<int>) -> bool {
    exists|d: ISet<int>| #[trigger] clk(t, c, d) && d.union(ancs(t.p, vs(todo))) == goal
}
proof fn lemma_nodes_ok(g: ChangeGraph) requires g_inv(g), ensures p_ok(pars(g)), forall|i: int| 0 <= i < tb(g).p.len() ==> #[trigger] tb(g).a[i] < tb(g).na, {
    lemma_p_ok(g);
    assert forall|i: int| 0 <= i < tb(g).p.len() implies #[trigger] tb(g).a[i] < tb(g).na by { assert(g.actors@[i] < g.seq_index@.len()); }
}

impl ChangeGraph {
    /// An empty graph tracking `actors` actors.
    // CHANGE [G1]: takes the number of actors instead of the actor table.
    pub(crate) fn new(actors: usize) -> (r: Self)
        ensures g_inv(r), r.hashes@.len() == 0, r.seq_index@.len() == actors,
    {
        let mut seq_index: Vec<Vec<NodeIdx>> = Vec::new();
        let mut top: Vec<Option<u32>> = Vec::new();
        let mut i = 0;
        while i < actors
            invariant 0 <= i <= actors, seq_index@.len() == i, top@.len() == i,
                forall|a: int| 0 <= a < i ==> #[trigger] seq_index@[a]@.len() == 0, forall|a: int| 0 <= a < i ==> #[trigger] top@[a] == None::<u32>,
            decreases actors - i
        { seq_index.push(Vec::new()); top.push(None); i += 1; }
        let ghost e0 = seq![0int];
        let ends = Ghost(e0);
        let r = Self {
            edges: Vec::new(),
            nodes_by_hash: HashMap::new(),
            hashes: Vec::new(),
            actors: Vec::new(),
            seq: Vec::new(),
            parents: Vec::new(),
            heads: BTreeSet::new(),
            clock_cache: HashMap::new(),
            seq_index,
            fragment_top: SeqClock(top),
            ends,
        };
        proof {
            broadcast use vstd::std_specs::btree::group_btree_axioms;
            assert(g_edges(r)); assert(g_hash(r)); assert(g_index(r)); assert(g_meta(r)); assert(g_heads(r));
        }
        r
    }

    pub(crate) fn len(&self) -> (r: usize)
        requires g_inv(*self),
        ensures r == cg_size(*self),
    {
        self.actors.len()
    }

    pub(crate) fn has_change(&self, hash: &ChangeHash) -> (r: bool)
        requires g_inv(*self),
        ensures r == cg_doc(*self).contains(rank(*hash)), r == self.hashes@.contains(*hash),
    {
        let r = self.nodes_by_hash.contains_key(hash);
        proof {
            if r { assert(self.hashes@[self.nodes_by_hash@[*hash] as int] == *hash); }
            if self.hashes@.contains(*hash) { let i = choose|i: int| 0 <= i < self.hashes@.len() && self.hashes@[i] == *hash; assert(self.nodes_by_hash@.contains_key(self.hashes@[i])); }
        }
        r
    }

    // CHANGE [G3]: walks the edge list into a Vec instead of returning an iterator.
    fn parents(&self, node_idx: NodeIdx) -> (r: Vec<NodeIdx>)
        requires g_edges(*self), node_idx < self.hashes@.len(),
        ensures r@.len() == par(*self, node_idx as int).len(), forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] == par(*self, node_idx as int)[k],
    {
        let mut out: Vec<NodeIdx> = Vec::new();
        let mut edge_idx = self.parents[node_idx as usize];
        let ghost i = node_idx as int;
        let ghost lo = self.ends@[i]; let ghost hi = self.ends@[i + 1];
        assert(self.parents@[i] == (if lo == hi { None::<u32> } else { Some(lo as u32) }));
        assert(0 <= lo <= hi <= self.edges@.len());
        proof {
            assert forall|k: int| lo <= k < hi implies #[trigger] self.edges@[k].next == (if k + 1 < hi { Some((k + 1) as u32) } else { None::<u32> }) by {
                assert((self.ends@[i], self.edges@[k]).1.target < i);
            }
        }
        while let Some(this_edge_idx) = edge_idx
            invariant 0 <= lo <= hi <= self.edges@.len(),
                forall|k: int| lo <= k < hi ==> #[trigger] self.edges@[k].next == (if k + 1 < hi { Some((k + 1) as u32) } else { None::<u32> }),
                self.edges@.len() < u32::MAX, lo + out@.len() <= hi,
                edge_idx == (if lo + out@.len() == hi { None::<u32> } else { Some((lo + out@.len()) as u32) }),
                forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] == self.edges@[lo + k].target,
            ensures edge_idx is None,
            decreases hi - lo - out@.len(),
        {
            let edge = &self.edges[this_edge_idx as usize];
            edge_idx = edge.next;
            out.push(edge.target);
        }
        out
    }

    // CHANGE [G3]: returns a Vec; the lookups `hashes.get(..)` never fail (proved), so they are plain indexing.
    pub(crate) fn deps(&self, hash: &ChangeHash) -> (r: Vec<ChangeHash>)
        requires g_inv(*self), cg_doc(*self).contains(rank(*hash)),
        ensures r@ == hdeps(*hash), vset(r@) == gdeps()(rank(*hash)),
    {
        let mut out: Vec<ChangeHash> = Vec::new();
        if let Some(node) = self.nodes_by_hash.get(hash) {
            let ghost i = *node as int;
            proof { assert(self.nodes_by_hash@.contains_key(*hash)); assert(g_dep(*self, i, hdeps(self.hashes@[i]).len() as int)); }
            let iter = self.parents(*node);
            let mut k = 0;
            while k < iter.len()
                invariant 0 <= k <= iter@.len(), out@.len() == k, g_dep(*self, i, hdeps(*hash).len() as int), self.hashes@[i] == *hash,
                    iter@.len() == par(*self, i).len(), forall|k: int| 0 <= k < iter@.len() ==> #[trigger] iter@[k] == par(*self, i)[k],
                    forall|q: int| 0 <= q < k ==> #[trigger] out@[q] == hdeps(*hash)[q],
                decreases iter@.len() - k,
            {
                let next = iter[k];
                assert(next == par(*self, i)[k as int]);
                out.push(self.hashes[next as usize]);
                k += 1;
            }
            assert(out@ =~= hdeps(*hash));
        } else {
            proof { assert(self.hashes@.contains(*hash)); let i = choose|i: int| 0 <= i < self.hashes@.len() && self.hashes@[i] == *hash; assert(self.nodes_by_hash@.contains_key(self.hashes@[i])); }
        }
        out
    }

    // CHANGE [G3]: returns a Vec instead of an iterator.
    fn heads_to_nodes(&self, heads: &[ChangeHash]) -> (r: Vec<NodeIdx>)
        requires g_inv(*self),
        ensures vs(r@) == known(*self, heads@),
    {
        let mut out: Vec<NodeIdx> = Vec::new();
        let mut i = 0;
        proof { assert(vs(out@) =~= known(*self, heads@.take(0))); }
        while i < heads.len()
            invariant 0 <= i <= heads@.len(), g_inv(*self), vs(out@) == known(*self, heads@.take(i as int)),
            decreases heads@.len() - i,
        {
            let h = &heads[i];
            let ghost a = known(*self, heads@.take(i as int)); let ghost b = known(*self, heads@.take(i as int + 1)); let ghost o = out@;
            proof {
                let s = heads@.take(i as int);
                assert(heads@.take(i as int + 1) =~= s.push(*h));
                assert forall|x: ChangeHash| s.push(*h).contains(x) <==> (s.contains(x) || x == *h) by { lemma_push_has(s, *h, x); }
            }
            if let Some(n) = self.nodes_by_hash.get(h) {
                out.push(*n);
                proof {
                    lemma_vs_push(o, *n);
                    assert(self.nodes_by_hash@.contains_key(*h));
                    assert(self.hashes@[*n as int] == *h);
                    assert forall|j: int| #[trigger] b.contains(j) <==> a.insert(*n as int).contains(j) by {
                        if 0 <= j < self.hashes@.len() { lemma_push_has(heads@.take(i as int), *h, self.hashes@[j]); }
                        if 0 <= j < self.hashes@.len() && self.hashes@[j] == *h { assert(self.nodes_by_hash@[self.hashes@[j]] == j); }
                    }
                    assert(b =~= a.insert(*n as int));
                }
            } else {
                proof {
                    assert forall|j: int| #[trigger] b.contains(j) <==> a.contains(j) by {
                        if 0 <= j < self.hashes@.len() { lemma_push_has(heads@.take(i as int), *h, self.hashes@[j]); }
                        if 0 <= j < self.hashes@.len() && self.hashes@[j] == *h { assert(self.nodes_by_hash@.contains_key(self.hashes@[j])); }
                    }
                    assert(b =~= a);
                }
            }
            i += 1;
        }
        assert(heads@.take(i as int) =~= heads@);
        out
    }

    pub(crate) fn seq_clock_for_heads(&self, heads: &[ChangeHash]) -> (r: SeqClock)
        requires g_inv(*self),
        ensures clk(tb(*self), r, ancs(pars(*self), known(*self, heads@))),
    {
        let nodes = self.heads_to_nodes(heads);
        // CHANGE [G4]: `nodes.collect()` into a BTreeSet
        let nodes = sorted_nodes(&nodes);
        proof { assert forall|k: int| 0 <= k < nodes@.len() implies #[trigger] nodes@[k] < self.hashes@.len() by { assert(vs(nodes@).contains(nodes@[k] as int)); } }
        self.calculate_clock(nodes)
    }

    fn clock_data_for(&self, idx: NodeIdx) -> (r: Option<u32>)
        requires idx < self.seq@.len(),
        ensures r == Some(self.seq@[idx as int]),
    {
        // CHANGE [G5]: `Some(*self.seq.get(i)?)`; the index is always valid (proved).
        Some(self.seq[idx as usize])
    }

    fn calculate_clock(&self, to_visit: Vec<NodeIdx>) -> (r: SeqClock)
        requires g_inv(*self), sorted(to_visit@), forall|k: int| 0 <= k < to_visit@.len() ==> #[trigger] to_visit@[k] < self.hashes@.len(),
        ensures clk(tb(*self), r, ancs(pars(*self), vs(to_visit@))),
    {
        let mut to_visit = to_visit;
        let ghost goal = ancs(pars(*self), vs(to_visit@));
        let mut clock = self.fragment_top.empty_like();
        proof { lemma_start(tb(*self), clock, to_visit@); }

        self.calculate_clock_inner(&mut clock, &mut to_visit, usize::MAX);

        // `assert!(to_visit.is_empty())` in the original
        assert(to_visit@.len() == 0);
        proof {
            let d = choose|d: ISet<int>| #[trigger] clk(tb(*self), clock, d) && d.union(ancs(pars(*self), vs(to_visit@))) == goal;
            assert(d =~= goal);
        }

        clock
    }

    // The two `assert!`s of the original are proved: a node is never visited twice, because parents come before children.
    fn calculate_clock_inner(
        &self,
        clock: &mut SeqClock,
        to_visit: &mut Vec<NodeIdx>,
        limit: usize,
    )
        requires g_inv(*self), sorted(old(to_visit)@), forall|k: int| 0 <= k < old(to_visit)@.len() ==> #[trigger] old(to_visit)@[k] < self.hashes@.len(),
            exists|goal: ISet<int>| progress(tb(*self), *old(clock), old(to_visit)@, goal),
        ensures
            forall|goal: ISet<int>| progress(tb(*self), *old(clock), old(to_visit)@, goal) ==> progress(tb(*self), *final(clock), final(to_visit)@, goal),
            sorted(final(to_visit)@), limit == usize::MAX ==> final(to_visit)@.len() == 0,
            forall|k: int| 0 <= k < final(to_visit)@.len() ==> old(to_visit)@.len() > 0 && #[trigger] final(to_visit)@[k] < old(to_visit)@.last(),
    {
        let ghost t = tb(*self);
        let ghost n = self.hashes@.len() as int;
        let ghost top: int = if to_visit@.len() > 0 { to_visit@.last() + 1 } else { 0 };
        let ghost mut hi: int = top;
        let ghost mut cur = to_visit@;
        proof { lemma_nodes_ok(*self); }
        // CHANGE [G4]: `visited` only serves the two assertions and the limit; it is a count here, the set is ghost.
        let mut visited: usize = 0;

        while let Some(idx) = to_visit.pop()
            invariant cur == to_visit@, g_inv(*self), t == tb(*self), n == self.hashes@.len(), n <= u32::MAX, p_ok(t.p), forall|i: int| 0 <= i < t.p.len() ==> #[trigger] t.a[i] < t.na,
                sorted(to_visit@), 0 <= hi <= top <= n, visited <= top - hi, hi <= top,
                top == (if old(to_visit)@.len() > 0 { old(to_visit)@.last() + 1 } else { 0 }),
                forall|k: int| 0 <= k < to_visit@.len() ==> #[trigger] to_visit@[k] < hi,
                hi == top || forall|k: int| 0 <= k < to_visit@.len() ==> #[trigger] to_visit@[k] < top - 1,
                exists|goal: ISet<int>| progress(t, *clock, to_visit@, goal),
                forall|goal: ISet<int>| progress(t, *old(clock), old(to_visit)@, goal) ==> progress(t, *clock, to_visit@, goal),
            ensures to_visit@.len() == 0 || (limit < usize::MAX && hi < top),
            decreases hi,
        {
            let ghost c0 = *clock; let ghost rest = to_visit@;
            let ghost whole = rest.push(idx);
            proof { assert(whole =~= cur); assert(whole.last() == idx); assert(whole.drop_last() =~= rest); assert forall|k: int| 0 <= k < rest.len() implies #[trigger] rest[k] < idx by { assert(whole[k] < whole[rest.len() as int]); } }
            assert(idx < hi && idx < n);
            visited = visited + 1;

            let actor = self.actors[idx as usize];
            let data = self.clock_data_for(idx);
            assert(t.a[idx as int] < t.na);
            assert(clock.0@.len() == t.na);
            clock.include(actor, data);
            let ghost c1 = *clock;

            if let Some(cached) = self.clock_cache.get(&idx) {
                assert(clk(t, *cached, ancs(t.p, one(idx as int))));
                SeqClock::merge(clock, cached);
                proof {
                    hi = idx as int; cur = to_visit@;
                    assert forall|goal: ISet<int>| progress(t, c0, whole, goal) implies progress(t, *clock, rest, goal) by {
                        lemma_step(t, c0, whole, goal, c1, Some(*cached), *clock, rest);
                    }
                }
            } else {
                let ps = self.parents(idx);
                let mut k = 0;
                proof { assert(vs(ps@.take(0)) =~= ISet::<int>::empty()); assert(vs(rest).union(vs(ps@.take(0))) =~= vs(rest)); }
                while k < ps.len()
                    invariant 0 <= k <= ps@.len(), sorted(to_visit@), vs(to_visit@) == vs(rest).union(vs(ps@.take(k as int))),
                        p_ok(t.p), idx < n, n == t.p.len(), ps@.len() == t.p[idx as int].len(), forall|k: int| 0 <= k < ps@.len() ==> #[trigger] ps@[k] == t.p[idx as int][k],
                    decreases ps@.len() - k
                {
                    // CHANGE [G4]: the filter `!visited.contains(p)` is dropped: a parent is smaller than every visited node.
                    let p = ps[k];
                    let ghost before = vs(to_visit@);
                    insert_node(to_visit, p);
                    proof {
                        assert(ps@.take(k as int + 1) =~= ps@.take(k as int).push(p)); lemma_vs_push(ps@.take(k as int), p);
                        assert(vs(to_visit@) =~= vs(rest).union(vs(ps@.take(k as int + 1))));
                    }
                    k += 1;
                }
                proof {
                    assert(ps@.take(k as int) =~= ps@);
                    assert forall|x: int| vs(ps@).contains(x) <==> pset(t.p[idx as int]).contains(x) by {
                        if vs(ps@).contains(x) { let q = choose|q: int| 0 <= q < ps@.len() && #[trigger] ps@[q] == x; assert(t.p[idx as int][q] == x); }
                        if pset(t.p[idx as int]).contains(x) { let q = choose|q: int| 0 <= q < t.p[idx as int].len() && #[trigger] t.p[idx as int][q] == x; assert(ps@[q] == x); }
                    }
                    assert(vs(ps@) =~= pset(t.p[idx as int]));
                    assert forall|q: int| 0 <= q < to_visit@.len() implies #[trigger] to_visit@[q] < idx by {
                        assert(vs(to_visit@).contains(to_visit@[q] as int));
                        if vs(rest).contains(to_visit@[q] as int) { let z = choose|z: int| 0 <= z < rest.len() && #[trigger] rest[z] == to_visit@[q]; assert(rest[z] < idx); }
                        else { let z = choose|z: int| 0 <= z < t.p[idx as int].len() && #[trigger] t.p[idx as int][z] == to_visit@[q]; assert(t.p[idx as int][z] < idx); }
                    }
                    hi = idx as int; cur = to_visit@;
                    assert forall|goal: ISet<int>| progress(t, c0, whole, goal) implies progress(t, *clock, to_visit@, goal) by {
                        lemma_step(t, c0, whole, goal, c1, None, *clock, to_visit@);
                    }
                }
                if visited > limit {
                    break;
                }
            }
        }
    }
}
proof fn lemma_push_has(s: Seq<ChangeHash>, h: ChangeHash, x: ChangeHash) ensures s.push(h).contains(x) <==> (s.contains(x) || x == h), {
    if s.push(h).contains(x) { let i = choose|i: int| 0 <= i < s.push(h).len() && s.push(h)[i] == x; if i < s.len() { assert(s[i] == x); } }
    if s.contains(x) { let i = choose|i: int| 0 <= i < s.len() && s[i] == x; assert(s.push(h)[i] == x); }
    assert(s.push(h)[s.len() as int] == h);
}
// an empty clock counts nothing yet
proof fn lemma_start(t: Tb, c: SeqClock, todo: Seq<u32>)
    requires c.0@.len() == t.na, forall|a: int| 0 <= a < c.0@.len() ==> #[trigger] c.0@[a] == None::<u32>,
    ensures progress(t, c, todo, ancs(t.p, vs(todo))),
{
    let e = ISet::<int>::empty();
    assert(clk(t, c, e)) by { assert forall|a: int| 0 <= a < t.na implies #[trigger] val(c, a) == 0 by { assert(c.0@[a] == None::<u32>); } }
    assert(e.union(ancs(t.p, vs(todo))) =~= ancs(t.p, vs(todo)));
}
// one visit: the node is counted, and its ancestors either too (cached clock) or its parents are put on the list
proof fn lemma_step(t: Tb, c0: SeqClock, whole: Seq<u32>, goal: ISet<int>, c1: SeqClock, cached: Option<SeqClock>, c2: SeqClock, todo: Seq<u32>)
    requires progress(t, c0, whole, goal), whole.len() > 0, p_ok(t.p), forall|i: int| 0 <= i < t.p.len() ==> #[trigger] t.a[i] < t.na,
        ({
            let i = whole.last() as int; let rest = whole.drop_last();
            &&& 0 <= i < t.p.len() && ck_ok(c1, t.na) && ck_ok(c2, t.na)
            &&& forall|a: int| 0 <= a < t.na ==> #[trigger] val(c1, a) == (if a == t.a[i] { imax(val(c0, a), t.s[i] as int) } else { val(c0, a) })
            &&& match cached {
                Some(k) => clk(t, k, ancs(t.p, one(i))) && vs(todo) == vs(rest) && forall|a: int| 0 <= a < t.na ==> #[trigger] val(c2, a) == imax(val(c1, a), val(k, a)),
                None => c2 == c1 && vs(todo) == vs(rest).union(pset(t.p[i])),
            }
        }),
    ensures progress(t, c2, todo, goal),
{
    let i = whole.last() as int; let rest = whole.drop_last();
    let d = choose|d: ISet<int>| #[trigger] clk(t, c0, d) && d.union(ancs(t.p, vs(whole))) == goal;
    lemma_clk_one(t, c0, d, i, c1);
    assert(whole =~= rest.push(whole.last())); lemma_vs_push(rest, whole.last());
    assert(vs(whole) =~= vs(rest).union(one(i)));
    lemma_ancs_union(t.p, vs(rest), one(i));
    lemma_unfold(t.p, i);
    match cached {
        Some(k) => {
            let e = d.insert(i).union(ancs(t.p, one(i)));
            lemma_clk_join(t, c1, d.insert(i), k, ancs(t.p, one(i)), c2);
            assert(e.union(ancs(t.p, vs(todo))) =~= goal);
        }
        None => {
            lemma_ancs_union(t.p, vs(rest), pset(t.p[i]));
            assert(d.insert(i).union(ancs(t.p, vs(todo))) =~= goal);
        }
    }
}

// =====================================================================================
// get_hashes and remove_ancestors
// =====================================================================================
// the nodes whose sequence number is above the clock's entry for their actor
pub open spec fn above(t: Tb, c: SeqClock) -> ISet<int> { ISet::new(|i: int| 0 <= i < t.p.len() && t.s[i] > val(c, t.a[i] as int)) }

impl ChangeGraph {
    fn get_build_indexes(&self, clock: SeqClock) -> (r: Vec<NodeIdx>)
        requires g_inv(*self), exists|s: ISet<int>| clk(tb(*self), clock, s),
        ensures sorted(r@), vs(r@) == above(tb(*self), clock),
    {
        let ghost t = tb(*self);
        let mut change_indexes: Vec<NodeIdx> = Vec::new();
        // walk the state from the given deps clock and add them into the vec
        // CHANGE [G3]: the two `extend` calls on slices are one loop that starts at `seq` or 0; no slice index can fail (proved).
        let mut actor_index: usize = 0;
        while actor_index < self.seq_index.len()
            invariant 0 <= actor_index <= self.seq_index@.len(), g_inv(*self), t == tb(*self), exists|s: ISet<int>| clk(tb(*self), clock, s),
                forall|i: int| #[trigger] vs(change_indexes@).contains(i) <==> above(t, clock).contains(i) && t.a[i] < actor_index,
            decreases self.seq_index@.len() - actor_index
        {
            let actor_changes = &self.seq_index[actor_index];
            let ghost a = actor_index as int;
            let ghost before = change_indexes@;
            let mut k: usize = 0;
            if let Some(seq) = clock.get_for_actor(&actor_index) {
                // find the change in this actors sequence of changes that corresponds to the max_op
                // recorded for them in the clock
                k = seq as usize;
            }
            proof {
                assert(k == val(clock, a)) by { assert(clock.0@.len() == t.na); }
                let s = choose|s: ISet<int>| clk(t, clock, s);
                if val(clock, a) > 0 { let i = choose|i: int| #[trigger] s.contains(i) && t.a[i] == a && t.s[i] == val(clock, a); assert(self.actors@[i] < self.seq_index@.len()); }
                assert(k <= actor_changes@.len());
            }
            let ghost lo = k as int;
            while k < actor_changes.len()
                invariant 0 <= lo <= k <= actor_changes@.len(), actor_changes@ == self.seq_index@[a]@, 0 <= a < self.seq_index@.len(),
                    forall|i: int| #[trigger] vs(change_indexes@).contains(i) <==> vs(before).contains(i) || exists|q: int| lo <= q < k && #[trigger] actor_changes@[q] == i,
                decreases actor_changes@.len() - k
            {
                proof { lemma_vs_push(change_indexes@, actor_changes@[k as int]); }
                change_indexes.push(actor_changes[k]);
                k += 1;
            }
            proof {
                assert forall|i: int| #[trigger] vs(change_indexes@).contains(i) <==> above(t, clock).contains(i) && t.a[i] < a + 1 by {
                    if vs(change_indexes@).contains(i) && !vs(before).contains(i) {
                        let q = choose|q: int| lo <= q < k && #[trigger] actor_changes@[q] == i;
                        assert(self.seq_index@[a]@[q] == i);
                        assert(t.a[i] == a && t.s[i] == q + 1);
                    }
                    if above(t, clock).contains(i) && t.a[i] == a {
                        assert(self.actors@[i] < self.seq_index@.len());
                        assert(actor_changes@[t.s[i] - 1] == i);
                    }
                }
            }
            actor_index += 1;
        }

        // ensure the changes are still in sorted order
        // CHANGE [G6]: `sort_unstable` is an insertion sort that also drops duplicates; `seq_index` has none (g_index).
        proof {
            assert forall|i: int| #[trigger] above(t, clock).contains(i) implies t.a[i] < actor_index by { assert(self.actors@[i] < self.seq_index@.len()); }
            assert(vs(change_indexes@) =~= above(t, clock));
        }
        sorted_nodes(&change_indexes)
    }

    // CHANGE [C3]: returns Vec instead of Cow<[ChangeHash]>.
    pub(crate) fn get_hashes(&self, have_deps: &Vec<ChangeHash>) -> (r: Vec<ChangeHash>)
        requires g_inv(*self), M::wf(gdeps(), N()), vset(have_deps@).subset_of(cg_doc(*self)),
        ensures
            r@.len() <= cg_size(*self),
            // never an ancestor of `have_deps`
            vset(r@).subset_of(cg_doc(*self).difference(M::closure(gdeps(), N(), vset(have_deps@)))),
            // and every other stored change, if actors are linear
            actors_linear(cg_doc(*self)) || have_deps@.len() == 0 ==> vset(r@) == cg_doc(*self).difference(M::closure(gdeps(), N(), vset(have_deps@))),
    {
        if have_deps.is_empty() {
            proof {
                lemma_reach_empty(gdeps(), N() as nat); assert(vset(have_deps@) =~= ISet::<int>::empty());
                assert(cg_doc(*self).difference(ISet::<int>::empty()) =~= cg_doc(*self));
            }
            clone_hashes(&self.hashes)
        } else {
            let clock = self.seq_clock_for_heads(have_deps.as_slice());
            let ghost k = known(*self, have_deps@);
            let ghost clock0 = clock;
            let nodes = self.get_build_indexes(clock);
            // CHANGE [G3]: filter_map/copied/collect as a loop.
            let mut out: Vec<ChangeHash> = Vec::new();
            let mut i = 0;
            proof { assert forall|q: int| 0 <= q < nodes@.len() implies #[trigger] nodes@[q] < self.hashes@.len() by { assert(vs(nodes@).contains(nodes@[q] as int)); } }
            while i < nodes.len()
                invariant 0 <= i <= nodes@.len(), out@.len() == i, forall|q: int| 0 <= q < nodes@.len() ==> #[trigger] nodes@[q] < self.hashes@.len(),
                    forall|q: int| 0 <= q < i ==> #[trigger] out@[q] == self.hashes@[nodes@[q] as int],
                    vs(nodes@) == above(tb(*self), clock0),
                decreases nodes@.len() - i
            {
                out.push(self.hashes[nodes[i] as usize]);
                i += 1;
            }
            proof {
                lemma_sorted_len(nodes@, self.hashes@.len() as int);
                lemma_above(*self, k, clock0);
                assert(vset(out@) =~= hset(*self, vs(nodes@))) by {
                    assert forall|x: int| vset(out@).contains(x) <==> hset(*self, vs(nodes@)).contains(x) by {
                        if vset(out@).contains(x) { let q = choose|q: int| 0 <= q < out@.len() && rank(#[trigger] out@[q]) == x; assert(vs(nodes@).contains(nodes@[q] as int)); }
                        if hset(*self, vs(nodes@)).contains(x) {
                            let j = choose|j: int| #[trigger] vs(nodes@).contains(j) && 0 <= j < self.hashes@.len() && rank(self.hashes@[j]) == x;
                            let q = choose|q: int| 0 <= q < nodes@.len() && #[trigger] nodes@[q] == j; assert(rank(out@[q]) == x);
                        }
                    }
                }
                assert(hset(*self, k) =~= vset(have_deps@)) by {
                    assert forall|x: int| vset(have_deps@).contains(x) implies hset(*self, k).contains(x) by {
                        let q = choose|q: int| 0 <= q < have_deps@.len() && rank(#[trigger] have_deps@[q]) == x;
                        assert(cg_doc(*self).contains(x));
                        let j = choose|j: int| 0 <= j < self.hashes@.len() && rank(#[trigger] self.hashes@[j]) == x;
                        assert(self.hashes@[j] == have_deps@[q]); assert(k.contains(j));
                    }
                }
            }
            out
        }
    }

    // CHANGE [G3]: `traverse_ancestors` with its closure is inlined; the closure always returns true.
    pub(crate) fn remove_ancestors(&self, changes: &mut BTreeSet<ChangeHash>, heads: &[ChangeHash])
        requires g_inv(*self), M::wf(gdeps(), N()),
        ensures bset(*final(changes)) == bset(*old(changes)).difference(M::closure(gdeps(), N(), vset(heads@).intersect(cg_doc(*self)))),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        let ghost p = pars(*self); let ghost n = self.hashes@.len() as int;
        let ghost k = known(*self, heads@); let ghost ch0 = changes@;
        let nodes = self.heads_to_nodes(heads);
        let mut to_visit = nodes;
        let mut visited: BTreeSet<NodeIdx> = BTreeSet::new();
        proof { lemma_p_ok(*self); lemma_obeys_u32(); lemma_tr_start(p, k, n, to_visit@); lemma_rem_start(ch0, self.hashes@); }
        let ghost mut cur = to_visit@;

        while let Some(idx) = to_visit.pop()
            invariant cur == to_visit@, g_edges(*self), p == pars(*self), n == self.hashes@.len(), p_ok(p), obeys_u32(),
                tr_inv(p, k, n, to_visit@, visited@), rem(ch0, self.hashes@, visited@, changes@),
            ensures to_visit@.len() == 0,
            decreases n - visited@.len(), to_visit@.len(),
        {
            let ghost rest = to_visit@; let ghost vis0 = visited@; let ghost chb = changes@;
            proof { assert(cur =~= rest.push(idx)); cur = rest; lemma_tr_len(p, k, n, rest.push(idx), vis0); }
            if visited.contains(&idx) {
                proof { lemma_tr_skip(p, k, n, rest, idx, vis0); }
                continue;
            } else {
                visited.insert(idx);
            }
            let hash = &self.hashes[idx as usize];
            changes.remove(hash);
            proof { lemma_rem_step(ch0, self.hashes@, vis0, chb, idx, changes@); }
            let ps = self.parents(idx);
            let mut q = 0;
            proof { assert(vs(ps@.take(0)) =~= ISet::<int>::empty()); assert(vs(rest).union(vs(ps@.take(0))) =~= vs(rest)); }
            while q < ps.len()
                invariant 0 <= q <= ps@.len(), vs(to_visit@) == vs(rest).union(vs(ps@.take(q as int))),
                decreases ps@.len() - q
            {
                proof { lemma_vs_push(to_visit@, ps@[q as int]); assert(ps@.take(q as int + 1) =~= ps@.take(q as int).push(ps@[q as int])); lemma_vs_push(ps@.take(q as int), ps@[q as int]); }
                to_visit.push(ps[q]);
                q += 1;
                proof { assert(vs(to_visit@) =~= vs(rest).union(vs(ps@.take(q as int)))); }
            }
            proof {
                cur = to_visit@;
                assert(ps@.take(q as int) =~= ps@);
                assert(ps@.len() == p[idx as int].len());
                lemma_tr_visit(p, k, n, rest, idx, vis0, ps@, to_visit@);
                lemma_tr_len(p, k, n, to_visit@, visited@);
            }
        }
        proof {
            lemma_tr_end(p, k, n, to_visit@, visited@);
            lemma_ancs_closure(*self, k);
            assert(hset(*self, k) =~= vset(heads@).intersect(cg_doc(*self))) by {
                assert forall|x: int| vset(heads@).intersect(cg_doc(*self)).contains(x) implies hset(*self, k).contains(x) by {
                    let q = choose|q: int| 0 <= q < heads@.len() && rank(#[trigger] heads@[q]) == x;
                    let j = choose|j: int| 0 <= j < self.hashes@.len() && rank(#[trigger] self.hashes@[j]) == x;
                    assert(self.hashes@[j] == heads@[q]); assert(k.contains(j));
                }
                assert forall|x: int| hset(*self, k).contains(x) implies vset(heads@).intersect(cg_doc(*self)).contains(x) by {
                    let i = choose|i: int| #[trigger] k.contains(i) && 0 <= i < self.hashes@.len() && rank(self.hashes@[i]) == x;
                    assert(self.hashes@.contains(self.hashes@[i]));
                }
            }
            lemma_rem_end(*self, ch0, visited@, changes@, ancs(p, k));
        }
    }
}
// ---- the walk of remove_ancestors: `todo` still to visit, `vis` visited, starting from `k`
#[verifier::opaque]
pub open spec fn tr_inv(p: Pars, k: ISet<int>, n: int, todo: Seq<u32>, vis: Set<u32>) -> bool {
    &&& n == p.len() && p_ok(p) && n <= u32::MAX && forall|i: int| #[trigger] k.contains(i) ==> 0 <= i < n
    &&& forall|i: int| #[trigger] vs(todo).contains(i) ==> ancs(p, k).contains(i) && 0 <= i < n
    &&& forall|v: u32| #[trigger] vis.contains(v) ==> ancs(p, k).contains(v as int) && v < n
    &&& forall|i: int| #[trigger] k.contains(i) ==> vs(todo).contains(i) || vis.contains(i as u32)
    &&& forall|v: u32, q: int| #[trigger] vis.contains(v) && 0 <= q < p[v as int].len() ==> vs(todo).contains(#[trigger] p[v as int][q]) || vis.contains(p[v as int][q] as u32)
}
proof fn lemma_tr_start(p: Pars, k: ISet<int>, n: int, todo: Seq<u32>)
    requires vs(todo) == k, n == p.len(), p_ok(p), n <= u32::MAX, forall|i: int| #[trigger] k.contains(i) ==> 0 <= i < n,
    ensures tr_inv(p, k, n, todo, Set::empty()),
{
    reveal(tr_inv);
    assert forall|i: int| #[trigger] k.contains(i) implies ancs(p, k).contains(i) by { assert(anc(p, i, i)); }
}
proof fn lemma_tr_len(p: Pars, k: ISet<int>, n: int, todo: Seq<u32>, vis: Set<u32>)
    requires tr_inv(p, k, n, todo, vis), ensures vis.len() <= n, todo.len() > 0 ==> 0 <= todo.last() < n,
{
    reveal(tr_inv);
    lemma_range(n as u32);
    vstd::set_lib::lemma_len_subset(vis, Set::<u32>::range(0, n as u32));
    if todo.len() > 0 { assert(vs(todo).contains(todo[todo.len() - 1] as int)); }
}
proof fn lemma_tr_skip(p: Pars, k: ISet<int>, n: int, rest: Seq<u32>, idx: u32, vis: Set<u32>)
    requires tr_inv(p, k, n, rest.push(idx), vis), vis.contains(idx), ensures tr_inv(p, k, n, rest, vis),
{
    reveal(tr_inv); lemma_vs_push(rest, idx);
    let old = rest.push(idx);
    assert forall|i: int| #[trigger] vs(rest).contains(i) implies ancs(p, k).contains(i) && 0 <= i < n by { assert(vs(old).contains(i)); }
    assert forall|x: int| #[trigger] k.contains(x) implies vs(rest).contains(x) || vis.contains(x as u32) by { assert(vs(old).contains(x) || vis.contains(x as u32)); }
    assert forall|v: u32, q: int| #[trigger] vis.contains(v) && 0 <= q < p[v as int].len() implies vs(rest).contains(#[trigger] p[v as int][q]) || vis.contains(p[v as int][q] as u32) by {
        assert(vs(old).contains(p[v as int][q]) || vis.contains(p[v as int][q] as u32));
    }
}
proof fn lemma_tr_visit(p: Pars, k: ISet<int>, n: int, rest: Seq<u32>, idx: u32, vis: Set<u32>, ps: Seq<u32>, todo: Seq<u32>)
    requires tr_inv(p, k, n, rest.push(idx), vis), vs(todo) == vs(rest).union(vs(ps)), idx < p.len(), ps.len() == p[idx as int].len(),
        forall|q: int| 0 <= q < ps.len() ==> #[trigger] ps[q] == p[idx as int][q],
    ensures tr_inv(p, k, n, todo, vis.insert(idx)),
{
    reveal(tr_inv);
    lemma_vs_push(rest, idx);
    let i = idx as int; let v2 = vis.insert(idx); let old = rest.push(idx);
    assert(vs(old).contains(i));
    let r = choose|r: int| #[trigger] k.contains(r) && anc(p, r, i);
    assert forall|q: int| 0 <= q < p[i].len() implies vs(todo).contains(#[trigger] p[i][q]) && ancs(p, k).contains(p[i][q]) by {
        assert(ps[q] == p[i][q]); assert(vs(ps).contains(ps[q] as int));
        lemma_anc_step(p, r, i, q);
    }
    assert forall|x: int| #[trigger] vs(todo).contains(x) implies ancs(p, k).contains(x) && 0 <= x < n by {
        if vs(rest).contains(x) { assert(vs(old).contains(x)); }
        else { let q = choose|q: int| 0 <= q < ps.len() && #[trigger] ps[q] == x; assert(p[i][q] == x); }
    }
    assert forall|v: u32, q: int| #[trigger] v2.contains(v) && 0 <= q < p[v as int].len() implies vs(todo).contains(#[trigger] p[v as int][q]) || v2.contains(p[v as int][q] as u32) by {
        if v != idx { assert(vis.contains(v)); assert(vs(old).contains(p[v as int][q]) || vis.contains(p[v as int][q] as u32)); }
    }
    assert forall|x: int| #[trigger] k.contains(x) implies vs(todo).contains(x) || v2.contains(x as u32) by { assert(vs(old).contains(x) || vis.contains(x as u32)); }
}
proof fn lemma_tr_end(p: Pars, k: ISet<int>, n: int, todo: Seq<u32>, vis: Set<u32>)
    requires tr_inv(p, k, n, todo, vis), todo.len() == 0,
    ensures forall|i: int| #[trigger] ancs(p, k).contains(i) <==> 0 <= i < n && vis.contains(i as u32), forall|v: u32| vis.contains(v) ==> v < n,
{
    reveal(tr_inv);
    let s = ISet::new(|i: int| 0 <= i < n && vis.contains(i as u32));
    assert(vs(todo) =~= ISet::<int>::empty());
    assert(pclosed(p, s)) by {
        assert forall|i: int, q: int| s.contains(i) && 0 <= i < p.len() && 0 <= q < p[i].len() implies s.contains(#[trigger] p[i][q]) by { let v = i as u32; assert(vis.contains(v)); assert(vis.contains(p[v as int][q] as u32)); }
    }
    assert forall|i: int| #[trigger] ancs(p, k).contains(i) <==> 0 <= i < n && vis.contains(i as u32) by {
        if ancs(p, k).contains(i) {
            let r = choose|r: int| #[trigger] k.contains(r) && anc(p, r, i);
            assert(s.contains(r)); lemma_pclosed(p, s, r, i); assert(s.contains(i));
        }
        if 0 <= i < n && vis.contains(i as u32) { assert(ancs(p, k).contains((i as u32) as int)); }
    }
}
// `ch` is `ch0` without the hashes of the visited nodes
#[verifier::opaque]
pub open spec fn rem(ch0: Set<ChangeHash>, hs: Seq<ChangeHash>, vis: Set<u32>, ch: Set<ChangeHash>) -> bool {
    forall|h: ChangeHash| #[trigger] ch.contains(h) <==> ch0.contains(h) && !(exists|v: u32| #[trigger] vis.contains(v) && hs[v as int] == h)
}
proof fn lemma_rem_start(ch0: Set<ChangeHash>, hs: Seq<ChangeHash>) ensures rem(ch0, hs, Set::empty(), ch0) { reveal(rem); }
proof fn lemma_rem_step(ch0: Set<ChangeHash>, hs: Seq<ChangeHash>, vis: Set<u32>, ch: Set<ChangeHash>, idx: u32, ch2: Set<ChangeHash>)
    requires rem(ch0, hs, vis, ch), ch2 == ch.remove(hs[idx as int]), ensures rem(ch0, hs, vis.insert(idx), ch2),
{
    reveal(rem);
    let v2 = vis.insert(idx);
    assert forall|h: ChangeHash| #[trigger] ch2.contains(h) <==> ch0.contains(h) && !(exists|v: u32| #[trigger] v2.contains(v) && hs[v as int] == h) by {
        if ch2.contains(h) { assert(ch.contains(h)); assert forall|v: u32| #[trigger] v2.contains(v) implies hs[v as int] != h by { if v != idx { assert(vis.contains(v)); } } }
        if ch0.contains(h) && !(exists|v: u32| #[trigger] v2.contains(v) && hs[v as int] == h) {
            assert(v2.contains(idx));
            assert forall|v: u32| #[trigger] vis.contains(v) implies hs[v as int] != h by { assert(v2.contains(v)); }
            assert(ch.contains(h));
        }
    }
}
proof fn lemma_rem_end(g: ChangeGraph, ch0: Set<ChangeHash>, vis: Set<u32>, ch: Set<ChangeHash>, s: ISet<int>)
    requires rem(ch0, g.hashes@, vis, ch), forall|i: int| #[trigger] s.contains(i) <==> 0 <= i < g.hashes@.len() && vis.contains(i as u32), forall|v: u32| vis.contains(v) ==> v < g.hashes@.len(),
        g.hashes@.len() <= u32::MAX,
    ensures rset(ch) == rset(ch0).difference(hset(g, s)),
{
    reveal(rem);
    let c = hset(g, s);
    assert forall|x: int| rset(ch).contains(x) <==> rset(ch0).difference(c).contains(x) by {
        if rset(ch).contains(x) {
            let h = choose|h: ChangeHash| #[trigger] ch.contains(h) && rank(h) == x;
            assert(ch0.contains(h));
            if c.contains(x) { let i = choose|i: int| #[trigger] s.contains(i) && 0 <= i < g.hashes@.len() && rank(g.hashes@[i]) == x; let v = i as u32; assert(vis.contains(v)); assert(g.hashes@[v as int] == h); }
        }
        if rset(ch0).difference(c).contains(x) {
            let h = choose|h: ChangeHash| #[trigger] ch0.contains(h) && rank(h) == x;
            if exists|v: u32| #[trigger] vis.contains(v) && g.hashes@[v as int] == h {
                let v = choose|v: u32| #[trigger] vis.contains(v) && g.hashes@[v as int] == h;
                assert(s.contains(v as int));
            }
            assert(ch.contains(h));
        }
    }
    assert(rset(ch) =~= rset(ch0).difference(c));
}
pub open spec fn obeys_u32() -> bool { vstd::laws_cmp::obeys_cmp::<u32>() && vstd::laws_cmp::obeys_cmp_concrete_eq::<u32>() }
proof fn lemma_obeys_u32() ensures obeys_u32() { broadcast use vstd::laws_cmp::group_laws_cmp; }
proof fn lemma_range(n: u32) ensures Set::<u32>::range(0, n).len() == n, forall|v: u32| Set::<u32>::range(0, n).contains(v) <==> v < n, { }
fn clone_hashes(v: &Vec<ChangeHash>) -> (r: Vec<ChangeHash>) ensures r@ == v@, {
    let mut r: Vec<ChangeHash> = Vec::new();
    let mut i = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(), r@.len() == i, forall|k: int| 0 <= k < i ==> #[trigger] r@[k] == v@[k],
        decreases v@.len() - i
    { r.push(v[i]); i += 1; }
    assert(r@ =~= v@);
    r
}
// strictly increasing numbers below n: at most n of them
proof fn lemma_sorted_len(v: Seq<u32>, n: int) requires sorted(v), forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] < n, 0 <= n, ensures v.len() <= n, decreases v.len(), {
    if v.len() > 0 {
        let m = v.last() as int; let w = v.drop_last();
        assert forall|k: int| 0 <= k < w.len() implies #[trigger] w[k] < m by { assert(v[k] < v[v.len() - 1]); }
        lemma_sorted_len(w, m);
    }
}
// The nodes above the clock of `k`'s ancestors are not ancestors; if actors are linear they are all the non-ancestors.
proof fn lemma_above(g: ChangeGraph, k: ISet<int>, c: SeqClock)
    requires g_inv(g), M::wf(gdeps(), N()), forall|i: int| #[trigger] k.contains(i) ==> 0 <= i < g.hashes@.len(), clk(tb(g), c, ancs(pars(g), k)),
    ensures
        hset(g, above(tb(g), c)).subset_of(cg_doc(g).difference(M::closure(gdeps(), N(), hset(g, k)))),
        actors_linear(cg_doc(g)) ==> hset(g, above(tb(g), c)) == cg_doc(g).difference(M::closure(gdeps(), N(), hset(g, k))),
{
    let t = tb(g); let p = pars(g); let u = hset(g, above(t, c)); let cl = M::closure(gdeps(), N(), hset(g, k));
    let w = cg_doc(g).difference(cl);
    lemma_ancs_closure(g, k); lemma_p_ok(g);
    assert forall|x: int| u.contains(x) implies w.contains(x) by {
        let i = choose|i: int| #[trigger] above(t, c).contains(i) && 0 <= i < g.hashes@.len() && rank(g.hashes@[i]) == x;
        assert(rank(g.hashes@[i]) == x);
        if cl.contains(x) {
            let j = choose|j: int| #[trigger] ancs(p, k).contains(j) && 0 <= j < g.hashes@.len() && rank(g.hashes@[j]) == x;
            lemma_same_node(g, i, j);
        }
    }
    if actors_linear(cg_doc(g)) {
        reveal(actors_linear);
        assert forall|x: int| w.contains(x) implies u.contains(x) by {
            let i = choose|i: int| 0 <= i < g.hashes@.len() && rank(#[trigger] g.hashes@[i]) == x;
            let a = t.a[i] as int;
            assert(g.actors@[i] < g.seq_index@.len());
            if t.s[i] <= val(c, a) {
                let j = choose|j: int| #[trigger] ancs(p, k).contains(j) && t.a[j] == a && t.s[j] == val(c, a);
                let hi = g.hashes@[i]; let hj = g.hashes@[j];
                assert(g.actors@[j] < g.seq_index@.len());
                assert(ancs(p, k).contains(i)) by {
                    if t.s[i] == t.s[j] { assert(g.seq_index@[a]@[g.seq@[i] - 1] == i); assert(g.seq_index@[a]@[g.seq@[j] - 1] == j); }
                    else {
                        assert(g.actors@[i] == g.actors@[j]);
                        assert(g.seq@[i] == hseq(hi) && g.seq@[j] == hseq(hj));
                        assert(cg_doc(g).contains(rank(hi)) && cg_doc(g).contains(rank(hj)));
                        assert(M::closure(gdeps(), N(), ISet::empty().insert(rank(hj))).contains(rank(hi)));
                        lemma_ancs_closure(g, one(j));
                        assert(hset(g, one(j)) =~= ISet::<int>::empty().insert(rank(hj))) by { assert(one(j).contains(j)); }
                        let q = choose|q: int| #[trigger] ancs(p, one(j)).contains(q) && 0 <= q < g.hashes@.len() && rank(g.hashes@[q]) == rank(hi);
                        lemma_same_node(g, q, i);
                        let r = choose|r: int| #[trigger] k.contains(r) && anc(p, r, j);
                        lemma_anc_trans(p, r, j, i);
                    }
                }
                assert(hset(g, ancs(p, k)).contains(x));
            }
            assert(above(t, c).contains(i));
        }
        assert(u =~= w);
    }
}
proof fn lemma_same_node(g: ChangeGraph, i: int, j: int)
    requires g_hash(g), 0 <= i < g.hashes@.len(), 0 <= j < g.hashes@.len(), g.hashes@[i] == g.hashes@[j], ensures i == j,
{ assert(g.nodes_by_hash@[g.hashes@[i]] == i); assert(g.nodes_by_hash@[g.hashes@[j]] == j); }
proof fn lemma_anc_trans(p: Pars, i: int, j: int, k: int) requires anc(p, i, j), anc(p, j, k), 0 <= i, ensures anc(p, i, k), decreases i, {
    if i != j {
        let q = choose|q: int| 0 <= q < p[i].len() && 0 <= #[trigger] p[i][q] < i && anc(p, p[i][q], j);
        lemma_anc_trans(p, p[i][q], j, k);
        assert(anc(p, p[i][q], k));
    }
}

// =====================================================================================
// Adding a change
// =====================================================================================
// `todo[k..]` still has to be merged into the clock
proof fn lemma_merge_next(t: Tb, c0: SeqClock, todo: Seq<u32>, k: int, sub: SeqClock, c1: SeqClock, goal: ISet<int>)
    requires progress(t, c0, todo.skip(k), goal), 0 <= k < todo.len(), clk(t, sub, ancs(t.p, one(todo[k] as int))),
        forall|i: int| 0 <= i < t.p.len() ==> #[trigger] t.a[i] < t.na, ck_ok(c1, t.na),
        forall|a: int| 0 <= a < t.na ==> #[trigger] val(c1, a) == imax(val(c0, a), val(sub, a)),
    ensures progress(t, c1, todo.skip(k + 1), goal),
{
    let d = choose|d: ISet<int>| #[trigger] clk(t, c0, d) && d.union(ancs(t.p, vs(todo.skip(k)))) == goal;
    let i = todo[k] as int; let rest = todo.skip(k + 1);
    assert(vs(todo.skip(k)) =~= vs(rest).union(one(i))) by {
        assert forall|x: int| vs(todo.skip(k)).contains(x) <==> vs(rest).union(one(i)).contains(x) by {
            if vs(todo.skip(k)).contains(x) { let q = choose|q: int| 0 <= q < todo.skip(k).len() && #[trigger] todo.skip(k)[q] == x; if q > 0 { assert(rest[q - 1] == x); } }
            if vs(rest).contains(x) { let q = choose|q: int| 0 <= q < rest.len() && #[trigger] rest[q] == x; assert(todo.skip(k)[q + 1] == x); }
            if x == i { assert(todo.skip(k)[0] == x); }
        }
    }
    lemma_ancs_union(t.p, vs(rest), one(i));
    let e = d.union(ancs(t.p, one(i)));
    lemma_clk_join(t, c0, d, sub, ancs(t.p, one(i)), c1);
    assert(e.union(ancs(t.p, vs(rest))) =~= goal);
}
proof fn lemma_progress_done(t: Tb, c: SeqClock, todo: Seq<u32>, goal: ISet<int>) requires progress(t, c, todo, goal), todo.len() == 0, ensures clk(t, c, goal), {
    let d = choose|d: ISet<int>| #[trigger] clk(t, c, d) && d.union(ancs(t.p, vs(todo))) == goal;
    assert(d =~= goal);
}
// while the last node's parents are being added: the first `k` are there
pub open spec fn g_part(g: ChangeGraph, k: int) -> bool {
    let n = g.hashes@.len() as int;
    &&& n > 0 && g_edges(g) && g_hash(g) && g_index(g) && g_meta(g) && g_heads(g)
    &&& forall|i: int| 0 <= i < n - 1 ==> #[trigger] g_dep(g, i, hdeps(g.hashes@[i]).len() as int)
    &&& g_dep(g, n - 1, k)
    &&& g_cache(tb_prev(g), g.clock_cache@) && ck_ok(g.fragment_top, g.seq_index@.len())
}
// the table without the last node
pub open spec fn tb_prev(g: ChangeGraph) -> Tb {
    Tb { p: pars(g).drop_last(), a: g.actors@.drop_last(), s: g.seq@.drop_last(), na: g.seq_index@.len() }
}
// cached clocks stay right when a node is added
proof fn lemma_cache_ext(g: ChangeGraph) requires g.hashes@.len() > 0, g.actors@.len() == g.hashes@.len(), g.seq@.len() == g.hashes@.len(), p_ok(pars(g)), g_cache(tb_prev(g), g.clock_cache@),
    ensures g_cache(tb(g), g.clock_cache@),
{
    let t0 = tb_prev(g); let t = tb(g); let x = t.p.last();
    assert(t.p =~= t0.p.push(x));
    assert forall|k: u32| #[trigger] g.clock_cache@.contains_key(k) implies k < t.p.len() && clk(t, g.clock_cache@[k], ancs(t.p, one(k as int))) by {
        let c = g.clock_cache@[k]; let a0 = ancs(t0.p, one(k as int)); let a1 = ancs(t.p, one(k as int));
        assert(clk(t0, c, a0));
        assert forall|j: int| a0.contains(j) <==> a1.contains(j) by { lemma_anc_push(t0.p, x, k as int, j); assert(one(k as int).contains(k as int)); }
        assert(a0 =~= a1);
        assert(p_ok(t0.p)) by { assert forall|i: int, q: int| 0 <= i < t0.p.len() && 0 <= q < t0.p[i].len() implies 0 <= #[trigger] t0.p[i][q] < i by { assert(t.p[i][q] < i); } }
        assert forall|i: int| #[trigger] a1.contains(i) implies 0 <= i < t.p.len() && t.s[i] <= val(c, t.a[i] as int) by { assert(a0.contains(i)); assert(t0.s[i] <= val(c, t0.a[i] as int)); }
        assert forall|a: int| 0 <= a < t.na && #[trigger] val(c, a) > 0 implies exists|i: int| #[trigger] a1.contains(i) && t.a[i] == a && t.s[i] == val(c, a) by {
            let i = choose|i: int| #[trigger] a0.contains(i) && t0.a[i] == a && t0.s[i] == val(c, a);
            assert(a1.contains(i));
        }
    }
}

// What add_change needs of its caller.
// - `n_ok`: fewer than 2^32 changes and edges (indices are u32; the real code truncates silently)
// - `seq` is the next number of its actor: the real code has an `assert_eq!` here and panics otherwise
// - `actor` is the index of the change's actor
pub open spec fn n_ok(g: ChangeGraph, c: Change) -> bool { g.hashes@.len() < u32::MAX && g.edges@.len() + c.dependencies@.len() < u32::MAX }
pub open spec fn can_add(g: ChangeGraph, c: Change, actor: int) -> bool {
    &&& 0 <= actor < g.seq_index@.len() && c.seq == g.seq_index@[actor]@.len() + 1
    &&& forall|i: int| 0 <= i < g.hashes@.len() ==> (#[trigger] g.actors@[i] == actor <==> hactor(g.hashes@[i]) == hactor(c.hash))
}
pub open spec fn has_deps(g: ChangeGraph, c: Change) -> bool { forall|k: int| 0 <= k < c.dependencies@.len() ==> g.hashes@.contains(#[trigger] c.dependencies@[k]) }

impl ChangeGraph {
    fn update_heads(&mut self, change: &Change)
        ensures final(self).heads@ == old(self).heads@.difference(change.dependencies@.to_set()).insert(change.hash),
            *final(self) == (ChangeGraph { heads: final(self).heads, ..*old(self) }),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        // CHANGE [G3]: `for d in change.deps()` -> while loop.
        let deps = change.deps();
        let mut i = 0;
        proof { assert(self.heads@ =~= old(self).heads@.difference(deps@.take(0).to_set())); }
        while i < deps.len()
            invariant 0 <= i <= deps@.len(), self.heads@ == old(self).heads@.difference(deps@.take(i as int).to_set()),
                *self == (ChangeGraph { heads: self.heads, ..*old(self) }),
            decreases deps@.len() - i
        {
            let d = &deps[i];
            self.heads.remove(d);
            proof {
                let a = deps@.take(i as int); let b = deps@.take(i as int + 1);
                assert(b =~= a.push(*d));
                assert forall|x: ChangeHash| b.contains(x) <==> (a.contains(x) || x == *d) by { lemma_push_has(a, *d, x); }
                assert(self.heads@ =~= old(self).heads@.difference(b.to_set()));
            }
            i += 1;
        }
        assert(deps@.take(i as int) =~= deps@);
        self.heads.insert(change.hash());
    }

    fn cache_clock(&mut self, node_idx: NodeIdx) -> (r: SeqClock)
        requires g_inv(*old(self)), node_idx < old(self).hashes@.len(),
        ensures g_inv(*final(self)), same_but_cache(*final(self), *old(self)),
            clk(tb(*old(self)), r, ancs(pars(*old(self)), one(node_idx as int))),
        decreases node_idx,
    {
        hide(g_edges); hide(g_index); hide(g_hash); hide(g_meta); hide(g_heads); hide(g_dep);
        let ghost t = tb(*self);
        let ghost goal = ancs(t.p, one(node_idx as int));
        let mut clock = self.fragment_top.empty_like();
        let mut to_visit: Vec<NodeIdx> = Vec::new();
        to_visit.push(node_idx);
        proof { lemma_start(t, clock, to_visit@); assert(vs(to_visit@) =~= one(node_idx as int)) by { assert(to_visit@[0] == node_idx); } }

        self.calculate_clock_inner(&mut clock, &mut to_visit, CACHE_STEP as usize * 2);

        // CHANGE [G3]: `for n in to_visit` -> while loop, same order.
        let mut k = 0;
        proof { assert(to_visit@.skip(0) =~= to_visit@); }
        while k < to_visit.len()
            invariant 0 <= k <= to_visit@.len(), g_inv(*self), g_inv(*old(self)), same_but_cache(*self, *old(self)), t == tb(*old(self)), t == tb(*self), node_idx < old(self).hashes@.len(),
                forall|q: int| 0 <= q < to_visit@.len() ==> #[trigger] to_visit@[q] < node_idx,
                progress(t, clock, to_visit@.skip(k as int), goal),
            decreases to_visit@.len() - k
        {
            let n = to_visit[k];
            let ghost c0 = clock;
            let sub = self.cache_clock(n);
            proof { lemma_inv_cache(*old(self), *self); lemma_nodes_ok(*self); let d = choose|d: ISet<int>| #[trigger] clk(t, clock, d) && d.union(ancs(t.p, vs(to_visit@.skip(k as int)))) == goal; assert(ck_ok(clock, t.na)); }
            SeqClock::merge(&mut clock, &sub);
            proof { lemma_merge_next(t, c0, to_visit@, k as int, sub, clock, goal); }
            k += 1;
        }
        proof { lemma_progress_done(t, clock, to_visit@.skip(k as int), goal); }

        let ghost before = *self;
        let copy = clock.clone();
        proof { lemma_clk_same(t, clock, copy, goal); }
        self.clock_cache.insert(node_idx, copy);
        proof {
            assert(self.clock_cache@ == before.clock_cache@.insert(node_idx, copy));
            lemma_inv_cache(before, *self);
        }

        clock
    }

    fn add_parent(&mut self, child_idx: NodeIdx, parent_hash: &ChangeHash, Ghost(k): Ghost<int>)
        requires g_part(*old(self), k), child_idx == old(self).hashes@.len() - 1, old(self).edges@.len() + 1 < u32::MAX,
            0 <= k < hdeps(old(self).hashes@[child_idx as int]).len(), *parent_hash == hdeps(old(self).hashes@[child_idx as int])[k],
            old(self).nodes_by_hash@.contains_key(*parent_hash), *parent_hash != old(self).hashes@[child_idx as int],
        ensures g_part(*final(self), k + 1), final(self).edges@.len() == old(self).edges@.len() + 1,
            final(self).hashes == old(self).hashes, final(self).seq_index == old(self).seq_index, final(self).nodes_by_hash == old(self).nodes_by_hash,
            final(self).actors == old(self).actors, final(self).seq == old(self).seq,
    {
        let ghost g0 = *self;
        let ghost n = self.hashes@.len() as int; let ghost c = child_idx as int;
        // CHANGE [G5]: `*self.nodes_by_hash.get(parent_hash).unwrap()`: the hash is always there (required; add_change checks it).
        let parent_idx = *self.nodes_by_hash.get(parent_hash).unwrap();
        proof { assert(self.hashes@[parent_idx as int] == *parent_hash); assert(parent_idx < c); }
        let new_edge_idx = self.edges.len() as u32;
        self.edges.push(Edge {
            target: parent_idx,
            next: None,
        });
        let ghost lo = g0.ends@[c]; let ghost hi = g0.ends@[n];
        assert(g0.parents@[c] == (if g0.ends@[c] == g0.ends@[c + 1] { None::<u32> } else { Some(g0.ends@[c] as u32) }));
        assert(0 <= lo <= hi);
        proof {
            assert forall|q: int| lo <= q < hi implies #[trigger] g0.edges@[q].next == (if q + 1 < hi { Some((q + 1) as u32) } else { None::<u32> }) by {
                assert((g0.ends@[c], g0.edges@[q]).1.target < c);
            }
        }

        // CHANGE [G5]: walking `&mut` references along the list -> walking the index.
        let child = self.parents[child_idx as usize];
        if let Some(edge_idx) = child {
            let mut edge = edge_idx;
            let ghost e1 = self.edges@;
            while let Some(next) = self.edges[edge as usize].next
                invariant lo <= edge < hi, hi < u32::MAX, hi == g0.edges@.len(), self.edges@ == g0.edges@.push(e1[hi]), e1 == self.edges@, e1.len() == hi + 1, 0 <= lo,
                    forall|q: int| lo <= q < hi ==> #[trigger] g0.edges@[q].next == (if q + 1 < hi { Some((q + 1) as u32) } else { None::<u32> }),
                ensures edge == hi - 1,
                decreases hi - edge
            {
                assert(self.edges@[edge as int] == g0.edges@[edge as int]);
                edge = next;
            }
            proof { assert(self.edges@[edge as int] == g0.edges@[edge as int]); }
            let target = self.edges[edge as usize].target;
            self.edges.set(edge as usize, Edge { target, next: Some(new_edge_idx) });
        } else {
            self.parents.set(child_idx as usize, Some(new_edge_idx));
        }
        proof {
            self.ends@ = g0.ends@.update(n, hi + 1);
            lemma_add_parent(g0, *self, parent_idx, k);
        }
    }
}
proof fn lemma_clk_same(t: Tb, a: SeqClock, b: SeqClock, s: ISet<int>) requires a.0@ == b.0@, clk(t, a, s), ensures clk(t, b, s), {
    assert forall|k: int| 0 <= k < t.na implies #[trigger] val(b, k) == val(a, k) by { }
    assert forall|k: int| 0 <= k < t.na && #[trigger] val(b, k) > 0 implies exists|i: int| #[trigger] s.contains(i) && t.a[i] == k && t.s[i] == val(b, k) by { assert(val(a, k) > 0); }
}
proof fn lemma_same_1(g: ChangeGraph, h: ChangeGraph) requires g_edges(g), same_but_cache(h, g), ensures g_edges(h), { }
proof fn lemma_same_2(g: ChangeGraph, h: ChangeGraph) requires g_index(g), same_but_cache(h, g), ensures g_index(h), { }
proof fn lemma_same_3(g: ChangeGraph, h: ChangeGraph) requires g_hash(g), same_but_cache(h, g), ensures g_hash(h), { }
proof fn lemma_same_4(g: ChangeGraph, h: ChangeGraph) requires g_meta(g), same_but_cache(h, g), ensures g_meta(h), { }
proof fn lemma_same_5(g: ChangeGraph, h: ChangeGraph) requires g_heads(g), same_but_cache(h, g), ensures g_heads(h), { }
// changing only the cache keeps the invariant if the new cache is right
proof fn lemma_inv_cache(g: ChangeGraph, h: ChangeGraph)
    requires g_inv(g), same_but_cache(h, g),
    ensures tb(h) == tb(g), g_cache(tb(g), h.clock_cache@) ==> g_inv(h),
{
    hide(g_edges); hide(g_index); hide(g_hash); hide(g_meta); hide(g_heads);
    assert forall|i: int| 0 <= i < g.hashes@.len() implies #[trigger] par(h, i) == par(g, i) by { assert(par(h, i) =~= par(g, i)); }
    assert(pars(h) =~= pars(g));
    lemma_same_1(g, h); lemma_same_2(g, h); lemma_same_3(g, h); lemma_same_4(g, h); lemma_same_5(g, h);
    assert forall|i: int| 0 <= i < h.hashes@.len() implies #[trigger] g_dep(h, i, hdeps(h.hashes@[i]).len() as int) by { assert(g_dep(g, i, hdeps(g.hashes@[i]).len() as int)); assert(par(h, i) == par(g, i)); }
}
// what add_parent did to the edges
pub open spec fn added(g0: ChangeGraph, g: ChangeGraph, parent: u32) -> bool {
    let n = g0.hashes@.len() as int; let hi = g0.ends@[n]; let lo = g0.ends@[n - 1]; let new = Edge { target: parent, next: None };
    &&& g == (ChangeGraph { edges: g.edges, parents: g.parents, ends: g.ends, ..g0 })
    &&& g.ends@ == g0.ends@.update(n, hi + 1)
    &&& if lo == hi { g.edges@ == g0.edges@.push(new) && g.parents@ == g0.parents@.update(n - 1, Some(hi as u32)) }
        else { g.edges@ == g0.edges@.push(new).update(hi - 1, Edge { target: g0.edges@[hi - 1].target, next: Some(hi as u32) }) && g.parents@ == g0.parents@ }
}
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_added_edges(g0: ChangeGraph, g: ChangeGraph, parent: u32)
    requires g0.hashes@.len() > 0, g_edges(g0), g0.edges@.len() + 1 < u32::MAX, parent < g0.hashes@.len() - 1, added(g0, g, parent),
    ensures g_edges(g),
{
    let n = g0.hashes@.len() as int; let hi = g0.ends@[n]; let lo = g0.ends@[n - 1];
    assert(0 <= lo <= hi);
    assert forall|i: int, j: int| 0 <= i <= j <= n implies 0 <= #[trigger] g.ends@[i] <= #[trigger] g.ends@[j] <= g.edges@.len() by { assert(0 <= g0.ends@[i] <= g0.ends@[j]); }
    assert forall|i: int| 0 <= i < n implies #[trigger] g.parents@[i] == (if g.ends@[i] == g.ends@[i + 1] { None::<u32> } else { Some(g.ends@[i] as u32) }) by {
        assert(g0.parents@[i] == (if g0.ends@[i] == g0.ends@[i + 1] { None::<u32> } else { Some(g0.ends@[i] as u32) }));
    }
    assert forall|i: int, q: int| 0 <= i < n && g.ends@[i] <= q < g.ends@[i + 1] implies
        (#[trigger] g.ends@[i], #[trigger] g.edges@[q]).1.target < i
        && g.edges@[q].next == (if q + 1 < g.ends@[i + 1] { Some((q + 1) as u32) } else { None::<u32> }) by {
        if i < n - 1 {
            assert(g0.ends@[i + 1] <= g0.ends@[n - 1]);
            assert((g0.ends@[i], g0.edges@[q]).1.target < i);
        } else if q < hi { assert((g0.ends@[i], g0.edges@[q]).1.target < i); }
    }
}
proof fn lemma_added_pars(g0: ChangeGraph, g: ChangeGraph, parent: u32)
    requires g0.hashes@.len() > 0, g_edges(g0), added(g0, g, parent),
    ensures forall|i: int| 0 <= i < g0.hashes@.len() - 1 ==> #[trigger] par(g, i) == par(g0, i), par(g, g0.hashes@.len() - 1) == par(g0, g0.hashes@.len() - 1).push(parent as int),
{
    let n = g0.hashes@.len() as int;
    assert(0 <= g0.ends@[n - 1] <= g0.ends@[n]);
    assert forall|i: int| 0 <= i < n - 1 implies #[trigger] par(g, i) == par(g0, i) by {
        assert(g0.ends@[i + 1] <= g0.ends@[n - 1]); assert(0 <= g0.ends@[i] <= g0.ends@[i + 1]);
        assert(par(g, i) =~= par(g0, i));
    }
    assert(par(g, n - 1) =~= par(g0, n - 1).push(parent as int));
}
proof fn lemma_add_parent(g0: ChangeGraph, g: ChangeGraph, parent: u32, k: int)
    requires g_part(g0, k), g0.edges@.len() + 1 < u32::MAX, parent < g0.hashes@.len() - 1,
        0 <= k < hdeps(g0.hashes@.last()).len(), g0.hashes@[parent as int] == hdeps(g0.hashes@.last())[k], added(g0, g, parent),
    ensures g_part(g, k + 1),
{
    let n = g0.hashes@.len() as int;
    lemma_added_edges(g0, g, parent); lemma_added_pars(g0, g, parent);
    assert forall|i: int| 0 <= i < n - 1 implies #[trigger] g_dep(g, i, hdeps(g.hashes@[i]).len() as int) by { assert(g_dep(g0, i, hdeps(g0.hashes@[i]).len() as int)); assert(par(g, i) == par(g0, i)); }
    assert(g_dep(g, n - 1, k + 1)) by {
        assert(g_dep(g0, n - 1, k));
        assert forall|q: int| 0 <= q < k + 1 implies 0 <= #[trigger] par(g, n - 1)[q] < g.hashes@.len() && g.hashes@[par(g, n - 1)[q]] == hdeps(g.hashes@[n - 1])[q] by {
            if q < k { assert(par(g, n - 1)[q] == par(g0, n - 1)[q]); }
        }
    }
    assert(tb_prev(g).p =~= tb_prev(g0).p) by { assert forall|i: int| 0 <= i < n - 1 implies tb_prev(g).p[i] == tb_prev(g0).p[i] by { assert(par(g, i) == par(g0, i)); } }
    assert(g_hash(g)); assert(g_index(g)); assert(g_meta(g)); assert(g_heads(g));
}

// what add_change does before the parents are linked
pub open spec fn grown(g0: ChangeGraph, g: ChangeGraph, c: Change, actor: usize) -> bool {
    let n = g0.hashes@.len();
    &&& g.hashes@ == g0.hashes@.push(c.hash) && g.actors@ == g0.actors@.push(actor) && g.seq@ == g0.seq@.push(c.seq as u32) && g.parents@ == g0.parents@.push(None)
    &&& g.nodes_by_hash@ == g0.nodes_by_hash@.insert(c.hash, n as u32) && g.edges@ == g0.edges@ && g.clock_cache == g0.clock_cache && g.fragment_top == g0.fragment_top
    &&& g.heads@ == g0.heads@.difference(c.dependencies@.to_set()).insert(c.hash)
    &&& g.seq_index@.len() == g0.seq_index@.len() && g.seq_index@[actor as int]@ == g0.seq_index@[actor as int]@.push(n as u32)
    &&& forall|a: int| 0 <= a < g.seq_index@.len() && a != actor ==> #[trigger] g.seq_index@[a] == g0.seq_index@[a]
    &&& g.ends@ == g0.ends@.push(g0.ends@.last())
}
// an actor has at most as many changes as the graph
proof fn lemma_actor_len(g: ChangeGraph, a: int) requires g_index(g), g.hashes@.len() <= u32::MAX, 0 <= a < g.seq_index@.len(), ensures g.seq_index@[a]@.len() <= g.hashes@.len(), {
    let v = g.seq_index@[a]@; let n = g.hashes@.len() as u32;
    assert(v.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && i != j implies v[i] != v[j] by { assert(g.seq@[g.seq_index@[a]@[i] as int] == i + 1); assert(g.seq@[g.seq_index@[a]@[j] as int] == j + 1); }
    }
    v.unique_seq_to_set();
    lemma_range(n);
    assert forall|x: u32| v.to_set().contains(x) implies Set::<u32>::range(0, n).contains(x) by { let k = choose|k: int| 0 <= k < v.len() && v[k] == x; assert(g.seq_index@[a]@[k] < g.hashes@.len()); }
    vstd::set_lib::lemma_len_subset(v.to_set(), Set::<u32>::range(0, n));
}
proof fn lemma_grown_edges(g0: ChangeGraph, g: ChangeGraph, c: Change, actor: usize)
    requires g_edges(g0), n_ok(g0, c), grown(g0, g, c, actor), ensures g_edges(g), forall|i: int| 0 <= i < g0.hashes@.len() ==> #[trigger] par(g, i) == par(g0, i), par(g, g0.hashes@.len() as int).len() == 0,
{
    let n = g0.hashes@.len() as int;
    assert forall|i: int, j: int| 0 <= i <= j <= n + 1 implies 0 <= #[trigger] g.ends@[i] <= #[trigger] g.ends@[j] <= g.edges@.len() by { let i2 = if i > n { n } else { i }; let j2 = if j > n { n } else { j }; assert(0 <= g0.ends@[i2] <= g0.ends@[j2]); }
    assert forall|i: int| 0 <= i < n + 1 implies #[trigger] g.parents@[i] == (if g.ends@[i] == g.ends@[i + 1] { None::<u32> } else { Some(g.ends@[i] as u32) }) by {
        if i < n { assert(g0.parents@[i] == (if g0.ends@[i] == g0.ends@[i + 1] { None::<u32> } else { Some(g0.ends@[i] as u32) })); }
    }
    assert forall|i: int, q: int| 0 <= i < n + 1 && g.ends@[i] <= q < g.ends@[i + 1] implies
        (#[trigger] g.ends@[i], #[trigger] g.edges@[q]).1.target < i
        && g.edges@[q].next == (if q + 1 < g.ends@[i + 1] { Some((q + 1) as u32) } else { None::<u32> }) by { assert((g0.ends@[i], g0.edges@[q]).1.target < i); }
    assert forall|i: int| 0 <= i < n implies #[trigger] par(g, i) == par(g0, i) by { assert(par(g, i) =~= par(g0, i)); }
}
proof fn lemma_grown_index(g0: ChangeGraph, g: ChangeGraph, c: Change, actor: usize)
    requires g_index(g0), g_edges(g0), n_ok(g0, c), can_add(g0, c, actor as int), grown(g0, g, c, actor), ensures g_index(g),
{
    let n = g0.hashes@.len() as int; let ix = g.seq_index@; let ix0 = g0.seq_index@;
    lemma_actor_len(g0, actor as int);
    assert forall|i: int| 0 <= i < n + 1 implies #[trigger] g.actors@[i] < ix.len() && 1 <= g.seq@[i] <= ix[g.actors@[i] as int]@.len() && ix[g.actors@[i] as int]@[g.seq@[i] - 1] == i by {
        if i < n {
            let a = g0.actors@[i] as int;
            assert(g.actors@[i] == a && g.seq@[i] == g0.seq@[i] && a < ix0.len());
            assert(1 <= g0.seq@[i] <= ix0[a]@.len() && ix0[a]@[g0.seq@[i] - 1] == i);
            if a != actor { assert(ix[a] == ix0[a]); } else { assert(ix[a]@[g.seq@[i] - 1] == ix0[a]@[g.seq@[i] - 1]); }
        } else { assert(g.actors@[i] == actor); }
    }
    assert forall|a: int, k: int| 0 <= a < ix.len() && 0 <= k < ix[a]@.len() implies (#[trigger] ix[a]@[k]) < n + 1 && g.actors@[ix[a]@[k] as int] == a && g.seq@[ix[a]@[k] as int] == k + 1 by {
        if a != actor { assert(ix[a] == ix0[a]); assert(ix0[a]@[k] < n); }
        else if k < ix0[a]@.len() { assert(ix[a]@[k] == ix0[a]@[k]); assert(ix0[a]@[k] < n); }
    }
}
proof fn lemma_grown_rest(g0: ChangeGraph, g: ChangeGraph, c: Change, actor: usize)
    requires g_inv(g0), n_ok(g0, c), can_add(g0, c, actor as int), has_deps(g0, c), change_ok(c), !g0.hashes@.contains(c.hash), grown(g0, g, c, actor),
    ensures g_hash(g), g_meta(g), g_heads(g),
{
    let n = g0.hashes@.len() as int; let hs0 = g0.hashes@; let hs = g.hashes@;
    lemma_actor_len(g0, actor as int);
    assert(g_hash(g)) by {
        assert forall|i: int| 0 <= i < n + 1 implies g.nodes_by_hash@.contains_key(#[trigger] hs[i]) && g.nodes_by_hash@[hs[i]] == i by {
            if i < n { assert(hs[i] == hs0[i]); assert(g0.nodes_by_hash@.contains_key(hs0[i])); assert(hs0.contains(hs0[i])); }
        }
        assert forall|h: ChangeHash| #[trigger] g.nodes_by_hash@.contains_key(h) implies g.nodes_by_hash@[h] < n + 1 && hs[g.nodes_by_hash@[h] as int] == h by {
            if h != c.hash { assert(g0.nodes_by_hash@.contains_key(h)); }
        }
    }
    assert(g_meta(g)) by {
        assert forall|i: int| 0 <= i < n + 1 implies #[trigger] g.seq@[i] == hseq(hs[i]) by { if i < n { assert(g0.seq@[i] == hseq(hs0[i])); } }
        assert forall|i: int, j: int| 0 <= i < n + 1 && 0 <= j < n + 1 implies (#[trigger] g.actors@[i] == #[trigger] g.actors@[j] <==> hactor(hs[i]) == hactor(hs[j])) by {
            if i < n && j < n { assert(g0.actors@[i] == g0.actors@[j] <==> hactor(hs0[i]) == hactor(hs0[j])); }
            else if i < n { assert(g0.actors@[i] == actor <==> hactor(hs0[i]) == hactor(c.hash)); }
            else if j < n { assert(g0.actors@[j] == actor <==> hactor(hs0[j]) == hactor(c.hash)); }
        }
    }
    assert(g_heads(g)) by {
        // no stored change depends on the new one: the stored changes' dependencies are stored
        assert forall|i: int| 0 <= i < n implies !hdeps(#[trigger] hs0[i]).contains(c.hash) by { if hdeps(hs0[i]).contains(c.hash) { lemma_par_dep(g0, i, c.hash); } }
        assert forall|h: ChangeHash| #[trigger] g.heads@.contains(h) <==> is_head(hs, h) by {
            lemma_push_has(hs0, c.hash, h);
            assert(hs[n] == c.hash);
            assert(c.dependencies@.to_set().contains(h) == hdeps(c.hash).contains(h));
            if h == c.hash {
                assert(!hdeps(c.hash).contains(h)) by { if hdeps(c.hash).contains(h) { let k = choose|k: int| 0 <= k < c.dependencies@.len() && c.dependencies@[k] == h; assert(hs0.contains(c.dependencies@[k])); } }
                assert forall|i: int| 0 <= i < hs.len() implies !hdeps(#[trigger] hs[i]).contains(h) by { if i < n { assert(hs[i] == hs0[i]); } }
            } else {
                assert(g0.heads@.contains(h) <==> is_head(hs0, h));
                if is_head(hs0, h) && !hdeps(c.hash).contains(h) { assert forall|i: int| 0 <= i < hs.len() implies !hdeps(#[trigger] hs[i]).contains(h) by { if i < n { assert(hs[i] == hs0[i]); } } }
                if is_head(hs, h) { assert forall|i: int| 0 <= i < n implies !hdeps(#[trigger] hs0[i]).contains(h) by { assert(hs[i] == hs0[i]); } }
            }
        }
    }
}
proof fn lemma_grown(g0: ChangeGraph, g: ChangeGraph, c: Change, actor: usize)
    requires g_inv(g0), n_ok(g0, c), can_add(g0, c, actor as int), has_deps(g0, c), change_ok(c), !g0.hashes@.contains(c.hash), grown(g0, g, c, actor),
    ensures g_part(g, 0),
{
    let n = g0.hashes@.len() as int;
    lemma_grown_edges(g0, g, c, actor); lemma_grown_index(g0, g, c, actor); lemma_grown_rest(g0, g, c, actor);
    assert forall|i: int| 0 <= i < n implies #[trigger] g_dep(g, i, hdeps(g.hashes@[i]).len() as int) by {
        assert(g_dep(g0, i, hdeps(g0.hashes@[i]).len() as int)); assert(par(g, i) == par(g0, i));
        assert forall|q: int| 0 <= q < hdeps(g.hashes@[i]).len() implies 0 <= #[trigger] par(g, i)[q] < g.hashes@.len() && g.hashes@[par(g, i)[q]] == hdeps(g.hashes@[i])[q] by { assert(0 <= par(g0, i)[q] < n); }
    }
    assert(g_dep(g, n, 0));
    let t0 = tb(g0); let t = tb_prev(g);
    assert(t.p =~= t0.p) by { assert forall|i: int| 0 <= i < n implies t.p[i] == t0.p[i] by { assert(par(g, i) == par(g0, i)); } }
    assert(t.a =~= t0.a); assert(t.s =~= t0.s);
}
proof fn lemma_part_done(g: ChangeGraph) requires g.hashes@.len() > 0, g_part(g, hdeps(g.hashes@.last()).len() as int), ensures g_inv(g), {
    lemma_p_ok(g); lemma_cache_ext(g);
}

impl ChangeGraph {
    // CHANGE [G2]: reduced to the columns kept here. CHANGE [G3]: takes the one change that add_change passes.
    fn add_nodes(&mut self, c: &Change, a: usize)
        ensures *final(self) == (ChangeGraph { actors: final(self).actors, seq: final(self).seq, parents: final(self).parents, ..*old(self) }),
            final(self).actors@ == old(self).actors@.push(a), final(self).seq@ == old(self).seq@.push(c.seq as u32), final(self).parents@ == old(self).parents@.push(None),
    {
        self.actors.push(a);
        self.seq.push(c.seq() as u32);
        self.parents.push(None);
    }

    pub(crate) fn add_change(
        &mut self,
        change: &Change,
        actor: usize,
    ) -> (r: Result<ChangeHash, MissingDep>)
        requires g_inv(*old(self)), change_ok(*change), n_ok(*old(self), *change),
            !old(self).hashes@.contains(change.hash) && has_deps(*old(self), *change) ==> can_add(*old(self), *change, actor as int),
        ensures
            match r {
                Ok(h) => h == change.hash && g_inv(*final(self)) && has_deps(*final(self), *change)
                    && final(self).seq_index@.len() == old(self).seq_index@.len()
                    && final(self).edges@.len() <= old(self).edges@.len() + change.dependencies@.len()
                    && if old(self).hashes@.contains(change.hash) { *final(self) == *old(self) } else { has_deps(*old(self), *change) && final(self).hashes@ == old(self).hashes@.push(change.hash)
                        && final(self).seq_index@[actor as int]@ == old(self).seq_index@[actor as int]@.push(old(self).hashes@.len() as u32)
                        && (forall|a: int| 0 <= a < old(self).seq_index@.len() && a != actor ==> #[trigger] final(self).seq_index@[a] == old(self).seq_index@[a])
                        && final(self).actors@ == old(self).actors@.push(actor) },
                Err(d) => *final(self) == *old(self) && change.dependencies@.contains(d.0) && !old(self).hashes@.contains(d.0),
            },
    {
        let ghost g0 = *self;
        let hash = change.hash();

        // CHANGE [G5]: `nodes_by_hash.contains_key` -> `has_change`, the same test.
        if self.has_change(&hash) {
            proof { lemma_present_deps(g0, *change); }
            return Ok(hash);
        }

        // CHANGE [G3]: `for h in change.deps().iter()` -> while loop, here and below.
        let deps = change.deps();
        let mut i = 0;
        while i < deps.len()
            invariant 0 <= i <= deps@.len(), deps@ == change.dependencies@, *self == g0, g_inv(g0), forall|k: int| 0 <= k < i ==> g0.hashes@.contains(#[trigger] deps@[k]),
            decreases deps@.len() - i
        {
            let h = &deps[i];
            if !self.has_change(h) {
                assert(change.dependencies@.contains(deps@[i as int]));
                return Err(MissingDep(*h));
            }
            i += 1;
        }

        let node_idx = self.hashes.len() as u32;

        self.add_nodes(change, actor);

        self.hashes.push(hash);
        self.nodes_by_hash.insert(hash, node_idx);
        self.update_heads(change);

        // CHANGE [G2]: author bookkeeping is dropped. The two assertions on `actor` and `seq` are preconditions (can_add).
        self.seq_index[actor].push(node_idx);
        proof {
            self.ends@ = self.ends@.push(self.ends@.last());
            lemma_grown(g0, *self, *change, actor);
        }
        let ghost g1 = *self;

        let mut i = 0;
        while i < deps.len()
            invariant 0 <= i <= deps@.len(), deps@ == change.dependencies@, change_ok(*change), g_part(*self, i as int), has_deps(g0, *change), !g0.hashes@.contains(change.hash),
                g1.hashes@ == g0.hashes@.push(change.hash), node_idx == g0.hashes@.len(), g1.edges@.len() == g0.edges@.len(), n_ok(g0, *change),
                self.edges@.len() == g0.edges@.len() + i, self.hashes == g1.hashes, self.seq_index == g1.seq_index, self.actors == g1.actors,
            decreases deps@.len() - i
        {
            let parent_hash = &deps[i];
            proof {
                assert(g0.hashes@.contains(deps@[i as int]));
                let j = choose|j: int| 0 <= j < g0.hashes@.len() && g0.hashes@[j] == deps@[i as int];
                assert(self.hashes@[j] == *parent_hash); assert(self.nodes_by_hash@.contains_key(self.hashes@[j]));
            }
            self.add_parent(node_idx, parent_hash, Ghost(i as int));
            i += 1;
        }
        proof { lemma_part_done(*self); }
        let ghost g2 = *self;

        // CHANGE [G5]: `(node_idx + 1).0.is_multiple_of(CACHE_STEP)`
        if (node_idx + 1) % CACHE_STEP == 0 {
            self.cache_clock(node_idx);
        }

        // CHANGE [G2]: `self.cache_fragment(node_idx)` dropped: it writes only the dropped fields.
        proof {
            assert forall|k: int| 0 <= k < change.dependencies@.len() implies self.hashes@.contains(#[trigger] change.dependencies@[k]) by { lemma_push_has(g0.hashes@, change.hash, change.dependencies@[k]); }
        }

        Ok(hash)
    }
}
// a stored change's dependencies are stored
proof fn lemma_present_deps(g: ChangeGraph, c: Change) requires g_inv(g), change_ok(c), g.hashes@.contains(c.hash), ensures has_deps(g, c), {
    let i = choose|i: int| 0 <= i < g.hashes@.len() && g.hashes@[i] == c.hash;
    assert forall|k: int| 0 <= k < c.dependencies@.len() implies g.hashes@.contains(#[trigger] c.dependencies@[k]) by { assert(hdeps(c.hash).contains(c.dependencies@[k])); lemma_par_dep(g, i, c.dependencies@[k]); }
}

// =====================================================================================
// A new actor, and the consequences of chained changes
// =====================================================================================
// where actor `a` goes when a slot is inserted at `at`
pub open spec fn sh(a: int, at: int) -> int { if a >= at { a + 1 } else { a } }
// `h` is `g` with an empty slot at `at`
pub open spec fn slotted(g: ChangeGraph, h: ChangeGraph, at: int) -> bool {
    &&& h.edges == g.edges && h.hashes == g.hashes && h.parents == g.parents && h.seq == g.seq && h.heads == g.heads && h.nodes_by_hash == g.nodes_by_hash && h.ends == g.ends
    &&& h.actors@.len() == g.actors@.len() && forall|i: int| 0 <= i < g.actors@.len() ==> #[trigger] h.actors@[i] == sh(g.actors@[i] as int, at)
    &&& h.seq_index@.len() == g.seq_index@.len() + 1 && h.seq_index@[at]@.len() == 0
    &&& forall|a: int| 0 <= a < g.seq_index@.len() ==> h.seq_index@[sh(a, at)] == #[trigger] g.seq_index@[a]
}
pub open spec fn clock_slotted(c: SeqClock, d: SeqClock, at: int) -> bool { d.0@ == c.0@.insert(at, None) }
proof fn lemma_clk_slot(g: ChangeGraph, h: ChangeGraph, at: int, c: SeqClock, d: SeqClock, s: ISet<int>)
    requires g_index(g), pars(h) == pars(g), slotted(g, h, at), g.actors@.len() == g.hashes@.len(), 0 <= at <= g.seq_index@.len(), clock_slotted(c, d, at), clk(tb(g), c, s),
    ensures clk(tb(h), d, s),
{
    let t = tb(g); let u = tb(h);
    assert forall|a: int| 0 <= a < t.na implies val(d, sh(a, at)) == #[trigger] val(c, a) by { }
    assert(val(d, at) == 0);
    assert forall|i: int| #[trigger] s.contains(i) implies 0 <= i < u.p.len() && u.s[i] <= val(d, u.a[i] as int) by {
        assert(t.s[i] <= val(c, t.a[i] as int)); assert(g.actors@[i] < g.seq_index@.len()); assert(h.actors@[i] == sh(g.actors@[i] as int, at));
        assert(val(d, sh(t.a[i] as int, at)) == val(c, t.a[i] as int));
    }
    assert forall|b: int| 0 <= b < u.na && #[trigger] val(d, b) > 0 implies exists|i: int| #[trigger] s.contains(i) && u.a[i] == b && u.s[i] == val(d, b) by {
        let a = if b > at { b - 1 } else { b };
        assert(b != at && sh(a, at) == b); assert(val(d, sh(a, at)) == val(c, a));
        let i = choose|i: int| #[trigger] s.contains(i) && t.a[i] == a && t.s[i] == val(c, a);
        assert(h.actors@[i] == sh(g.actors@[i] as int, at));
    }
    assert(ck_ok(d, u.na)) by { assert forall|a: int| 0 <= a < u.na implies #[trigger] d.0@[a] != Some(0u32) by { if a < at { assert(c.0@[a] != Some(0u32)); } else if a > at { assert(c.0@[a - 1] != Some(0u32)); } } }
}
proof fn lemma_slotted_pars(g: ChangeGraph, h: ChangeGraph, at: int) requires slotted(g, h, at), ensures pars(h) == pars(g), forall|i: int| 0 <= i < g.hashes@.len() ==> #[trigger] par(h, i) == par(g, i), {
    assert forall|i: int| 0 <= i < g.hashes@.len() implies #[trigger] par(h, i) == par(g, i) by { assert(par(h, i) =~= par(g, i)); }
    assert(pars(h) =~= pars(g));
}
proof fn lemma_slotted_edges(g: ChangeGraph, h: ChangeGraph, at: int) requires slotted(g, h, at), g_edges(g), ensures g_edges(h), { }
proof fn lemma_slotted_hash(g: ChangeGraph, h: ChangeGraph, at: int) requires slotted(g, h, at), g_hash(g), g_heads(g), ensures g_hash(h), g_heads(h), { }
proof fn lemma_slotted_index(g: ChangeGraph, h: ChangeGraph, at: int) requires slotted(g, h, at), g_index(g), g_meta(g), g.actors@.len() == g.hashes@.len(), 0 <= at <= g.seq_index@.len(), ensures g_index(h), g_meta(h), {
    let n = g.hashes@.len(); let ix = g.seq_index@; let jx = h.seq_index@;
    assert forall|i: int| 0 <= i < n implies #[trigger] h.actors@[i] < jx.len() && 1 <= h.seq@[i] <= jx[h.actors@[i] as int]@.len() && jx[h.actors@[i] as int]@[h.seq@[i] - 1] == i by {
        let a = g.actors@[i] as int; assert(a < ix.len()); assert(jx[sh(a, at)] == ix[a]);
    }
    assert forall|b: int, k: int| 0 <= b < jx.len() && 0 <= k < jx[b]@.len() implies (#[trigger] jx[b]@[k]) < n && h.actors@[jx[b]@[k] as int] == b && h.seq@[jx[b]@[k] as int] == k + 1 by {
        let a = if b > at { b - 1 } else { b };
        assert(b != at); assert(sh(a, at) == b); assert(jx[sh(a, at)] == ix[a]); assert(ix[a]@[k] < n);
        assert(h.actors@[ix[a]@[k] as int] == sh(g.actors@[ix[a]@[k] as int] as int, at));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] h.seq@[i] == hseq(h.hashes@[i]) by { assert(g.seq@[i] == hseq(g.hashes@[i])); }
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies (#[trigger] h.actors@[i] == #[trigger] h.actors@[j] <==> hactor(h.hashes@[i]) == hactor(h.hashes@[j])) by {
        assert(h.actors@[i] == sh(g.actors@[i] as int, at)); assert(h.actors@[j] == sh(g.actors@[j] as int, at));
        assert(g.actors@[i] == g.actors@[j] <==> hactor(g.hashes@[i]) == hactor(g.hashes@[j]));
    }
}
impl SeqClock {
    // CHANGE [G1]: takes the position instead of an ActorShift token.
    pub(crate) fn shift_actor(&mut self, at: usize)
        requires at <= old(self).0@.len(), ensures clock_slotted(*old(self), *final(self), at as int),
    {
        self.0.insert(at, None)
    }
}
impl ChangeGraph {
    /// Make room for an actor just inserted into the document's actor table.
    // CHANGE [G1]: takes the position instead of an ActorShift token.
    pub(crate) fn insert_actor(&mut self, at: usize)
        requires g_inv(*old(self)), at <= old(self).seq_index@.len(),
        ensures g_inv(*final(self)), slotted(*old(self), *final(self), at as int),
    {
        hide(g_edges); hide(g_index); hide(g_hash); hide(g_meta); hide(g_heads);
        let ghost g0 = *self; let ghost n = self.hashes@.len() as int;
        proof { reveal(g_edges); assert forall|i: int| 0 <= i < n implies #[trigger] self.actors@[i] < self.seq_index@.len() by { reveal(g_index); } }
        assert(self.seq_index.len() == g0.seq_index@.len());
        // CHANGE [G3]: `ActorRefs::shift_actors` is a loop.
        let mut i: usize = 0;
        while i < self.actors.len()
            invariant 0 <= i <= n, n == g0.actors@.len(), self.actors@.len() == n, *self == (ChangeGraph { actors: self.actors, ..g0 }), g0.seq_index@.len() <= usize::MAX,
                forall|k: int| 0 <= k < n ==> #[trigger] g0.actors@[k] < g0.seq_index@.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] self.actors@[k] == sh(g0.actors@[k] as int, at as int),
                forall|k: int| i <= k < n ==> #[trigger] self.actors@[k] == g0.actors@[k],
            decreases n - i
        {
            let a = self.actors[i];
            assert(g0.actors@[i as int] < g0.seq_index@.len());
            if a >= at { self.actors.set(i, a + 1); }
            i += 1;
        }

        // CHANGE [G3]: `for clock in self.clock_cache.values_mut()` -> each cached clock is taken out, shifted and put back.
        let mut cache: HashMap<NodeIdx, SeqClock> = HashMap::new();
        let ghost m0 = g0.clock_cache@;
        let mut k: usize = 0;
        while k < self.hashes.len()
            invariant 0 <= k <= n, n == self.hashes@.len(), n <= u32::MAX, at <= g0.seq_index@.len(), g_cache(tb(g0), m0),
                *self == (ChangeGraph { actors: self.actors, clock_cache: self.clock_cache, ..g0 }), m0 == g0.clock_cache@,
                forall|q: u32| #[trigger] cache@.contains_key(q) <==> q < k && m0.contains_key(q),
                forall|q: u32| #[trigger] cache@.contains_key(q) ==> clock_slotted(m0[q], cache@[q], at as int),
                forall|q: u32| #[trigger] self.clock_cache@.contains_key(q) <==> q >= k && m0.contains_key(q),
                forall|q: u32| #[trigger] self.clock_cache@.contains_key(q) ==> self.clock_cache@[q] == m0[q],
            decreases n - k
        {
            let key = k as u32;
            assert(self.clock_cache@.contains_key(key) <==> m0.contains_key(key));
            if let Some(clock) = self.clock_cache.remove(&key) {
                let mut clock = clock;
                assert(clk(tb(g0), m0[key], ancs(tb(g0).p, one(key as int))));
                clock.shift_actor(at);
                cache.insert(key, clock);
            }
            k += 1;
        }
        // CHANGE [G2]: the loop over `fragments` is dropped with that field.
        self.clock_cache = cache;
        self.fragment_top.shift_actor(at);
        self.seq_index.insert(at, Vec::new());
        proof {
            let h = *self; let p = at as int;
            assert(slotted(g0, h, p)) by { assert(self.seq_index@ == g0.seq_index@.insert(p, self.seq_index@[p])); }
            lemma_slotted_pars(g0, h, p); lemma_slotted_edges(g0, h, p); lemma_slotted_hash(g0, h, p); lemma_slotted_index(g0, h, p);
            assert forall|i: int| 0 <= i < n implies #[trigger] g_dep(h, i, hdeps(h.hashes@[i]).len() as int) by { assert(g_dep(g0, i, hdeps(g0.hashes@[i]).len() as int)); assert(par(h, i) == par(g0, i)); }
            assert(g_cache(tb(h), h.clock_cache@)) by {
                assert forall|q: u32| #[trigger] h.clock_cache@.contains_key(q) implies q < n && clk(tb(h), h.clock_cache@[q], ancs(tb(h).p, one(q as int))) by {
                    assert(m0.contains_key(q)); assert(clk(tb(g0), m0[q], ancs(tb(g0).p, one(q as int))));
                    lemma_clk_slot(g0, h, p, m0[q], h.clock_cache@[q], ancs(tb(g0).p, one(q as int)));
                }
            }
            assert(ck_ok(h.fragment_top, h.seq_index@.len())) by { let c = g0.fragment_top.0@; assert forall|a: int| 0 <= a < h.seq_index@.len() implies #[trigger] h.fragment_top.0@[a] != Some(0u32) by { if a < p { assert(c[a] != Some(0u32)); } else if a > p { assert(c[a - 1] != Some(0u32)); } } }
        }
    }

    pub(crate) fn seq_for_actor(&self, actor: usize) -> (r: u64)
        requires actor < self.seq_index@.len(), ensures r == self.seq_index@[actor as int]@.len(),
    {
        // CHANGE [G5]: `get(actor).map(..).unwrap_or(0)`; the index is always valid (required).
        self.seq_index[actor].len() as u64
    }
    pub(crate) fn is_empty(&self) -> (r: bool)
        requires g_inv(*self), ensures r == (self.hashes@.len() == 0),
    {
        self.actors.is_empty()
    }
}
// a chained change whose dependencies are stored has its actor's previous change stored
pub proof fn lemma_prev_stored(g: ChangeGraph, h: ChangeHash)
    requires g_inv(g), M::wf(gdeps(), N()), chain_ok(h), hseq(h) > 1, forall|d: ChangeHash| hdeps(h).contains(d) ==> g.hashes@.contains(d),
    ensures exists|i: int| 0 <= i < g.hashes@.len() && #[trigger] hactor(g.hashes@[i]) == hactor(h) && hseq(g.hashes@[i]) == hseq(h) - 1 && M::closure(gdeps(), N(), vset(hdeps(h))).contains(rank(g.hashes@[i])),
{
    let p = choose|p: ChangeHash| #[trigger] hactor(p) == hactor(h) && hseq(p) == hseq(h) - 1 && M::closure(gdeps(), N(), vset(hdeps(h))).contains(rank(p));
    lemma_g_closed(g);
    assert(vset(hdeps(h)).subset_of(cg_doc(g))) by {
        assert forall|x: int| vset(hdeps(h)).contains(x) implies cg_doc(g).contains(x) by { let k = choose|k: int| 0 <= k < hdeps(h).len() && rank(#[trigger] hdeps(h)[k]) == x; assert(hdeps(h).contains(hdeps(h)[k])); }
    }
    lemma_reach_sub(gdeps(), vset(hdeps(h)), N() as nat, cg_doc(g));
    assert(cg_doc(g).contains(rank(p)));
    let i = choose|i: int| 0 <= i < g.hashes@.len() && g.hashes@[i] == p;
    assert(hactor(g.hashes@[i]) == hactor(h));
}
// two stored changes with the same actor and number are the same change
pub proof fn lemma_same_seq(g: ChangeGraph, i: int, j: int)
    requires g_inv(g), 0 <= i < g.hashes@.len(), 0 <= j < g.hashes@.len(), hactor(g.hashes@[i]) == hactor(g.hashes@[j]), hseq(g.hashes@[i]) == hseq(g.hashes@[j]), ensures i == j,
{
    assert(g.actors@[i] == g.actors@[j]); assert(g.seq@[i] == hseq(g.hashes@[i])); assert(g.seq@[j] == hseq(g.hashes@[j]));
    assert(g.actors@[i] < g.seq_index@.len());
    assert(g.seq_index@[g.actors@[i] as int]@[g.seq@[i] - 1] == i); assert(g.seq_index@[g.actors@[j] as int]@[g.seq@[j] - 1] == j);
}
proof fn lemma_linear_at(g: ChangeGraph, i: int, j: int)
    requires g_inv(g), M::wf(gdeps(), N()), chained(cg_doc(g)), 0 <= i < g.hashes@.len(), 0 <= j < g.hashes@.len(),
        hactor(g.hashes@[i]) == hactor(g.hashes@[j]), hseq(g.hashes@[i]) < hseq(g.hashes@[j]),
    ensures M::closure(gdeps(), N(), ISet::empty().insert(rank(g.hashes@[j]))).contains(rank(g.hashes@[i])),
    decreases hseq(g.hashes@[j]),
{
    reveal(chained);
    let x = g.hashes@[i]; let y = g.hashes@[j]; let d = gdeps(); let n = N();
    assert(g.hashes@.contains(y)); assert(cg_doc(g).contains(rank(y))); assert(chain_ok(y));
    assert forall|e: ChangeHash| hdeps(y).contains(e) implies g.hashes@.contains(e) by { lemma_par_dep(g, j, e); }
    assert(hseq(x) >= 1) by { assert(g.hashes@.contains(x)); assert(cg_doc(g).contains(rank(x))); assert(chain_ok(x)); }
    lemma_prev_stored(g, y);
    let m = choose|m: int| 0 <= m < g.hashes@.len() && #[trigger] hactor(g.hashes@[m]) == hactor(y) && hseq(g.hashes@[m]) == hseq(y) - 1 && M::closure(d, n, vset(hdeps(y))).contains(rank(g.hashes@[m]));
    let p = g.hashes@[m]; let cy = M::closure(d, n, ISet::empty().insert(rank(y)));
    assert(M::bounded(ISet::<int>::empty().insert(rank(y)), n));
    lemma_closure_closed(d, n, ISet::empty().insert(rank(y)));
    assert(vset(hdeps(y)).subset_of(cy)) by { assert(cy.contains(rank(y))); assert(d(rank(y)) == vset(hdeps(y))); }
    lemma_reach_sub(d, vset(hdeps(y)), n as nat, cy);
    assert(cy.contains(rank(p)));
    if hseq(x) == hseq(p) { lemma_same_seq(g, i, m); } else {
        lemma_linear_at(g, i, m);
        lemma_reach_sub(d, ISet::empty().insert(rank(p)), n as nat, cy);
    }
}
pub proof fn lemma_linear(g: ChangeGraph) requires g_inv(g), M::wf(gdeps(), N()), chained(cg_doc(g)), ensures actors_linear(cg_doc(g)), {
    reveal(actors_linear);
    assert forall|x: ChangeHash, y: ChangeHash| #![trigger rank(x), rank(y)]
        cg_doc(g).contains(rank(x)) && cg_doc(g).contains(rank(y)) && hactor(x) == hactor(y) && hseq(x) < hseq(y)
            implies M::closure(gdeps(), N(), ISet::empty().insert(rank(y))).contains(rank(x)) by {
        let i = choose|i: int| 0 <= i < g.hashes@.len() && g.hashes@[i] == x; let j = choose|j: int| 0 <= j < g.hashes@.len() && g.hashes@[j] == y;
        lemma_linear_at(g, i, j);
    }
}
// the heads after one more change
pub proof fn lemma_head_push(g: ChangeGraph, h: ChangeHash, x: ChangeHash)
    requires g_inv(g), !g.hashes@.contains(h), forall|d: ChangeHash| hdeps(h).contains(d) ==> g.hashes@.contains(d),
    ensures is_head(g.hashes@.push(h), x) <==> x == h || (is_head(g.hashes@, x) && !hdeps(h).contains(x)),
{
    let hs0 = g.hashes@; let hs = hs0.push(h); let n = hs0.len() as int;
    assert forall|i: int| 0 <= i < n implies !hdeps(#[trigger] hs0[i]).contains(h) by { if hdeps(hs0[i]).contains(h) { lemma_par_dep(g, i, h); } }
    lemma_push_has(hs0, h, x); assert(hs[n] == h);
    if x == h { assert forall|i: int| 0 <= i < hs.len() implies !hdeps(#[trigger] hs[i]).contains(x) by { if i < n { assert(hs[i] == hs0[i]); } } }
    else {
        if is_head(hs0, x) && !hdeps(h).contains(x) { assert forall|i: int| 0 <= i < hs.len() implies !hdeps(#[trigger] hs[i]).contains(x) by { if i < n { assert(hs[i] == hs0[i]); } } }
        if is_head(hs, x) { assert forall|i: int| 0 <= i < n implies !hdeps(#[trigger] hs0[i]).contains(x) by { assert(hs[i] == hs0[i]); } }
    }
}
// CAPACITY, a condition on receiving: the graph numbers changes and edges with 32 bits and does not check for overflow, so
// the changes of the document, the queue and the message together must be fewer than 2^32 - 1, and so must their dependencies.
#[verifier::opaque]
pub open spec fn cap(s: ISet<int>) -> bool {
    forall|hs: Seq<ChangeHash>| #![trigger vset(hs)] hs.no_duplicates() && vset(hs).subset_of(s) ==> hs.len() < u32::MAX && total(hs) < u32::MAX
}
pub proof fn lemma_cap_sub(s: ISet<int>, t: ISet<int>) requires cap(t), s.subset_of(t), ensures cap(s), {
    reveal(cap);
    assert forall|hs: Seq<ChangeHash>| #![trigger vset(hs)] hs.no_duplicates() && vset(hs).subset_of(s) implies hs.len() < u32::MAX && total(hs) < u32::MAX by { assert(vset(hs).subset_of(t)); }
}
pub proof fn lemma_cap(g: ChangeGraph, c: Change, s: ISet<int>)
    requires g_inv(g), cap(s), change_ok(c), !g.hashes@.contains(c.hash), cg_doc(g).subset_of(s), s.contains(rank(c.hash)), ensures n_ok(g, c),
{
    reveal(cap);
    let hs = g.hashes@.push(c.hash);
    lemma_total(g); assert(hs.drop_last() =~= g.hashes@); assert(total(hs) == total(g.hashes@) + c.dependencies@.len());
    assert(hs.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < hs.len() && 0 <= j < hs.len() && i != j implies hs[i] != hs[j] by {
            if i < g.hashes@.len() { assert(g.hashes@[i] == hs[i]); assert(g.hashes@.contains(hs[i])); assert(g.nodes_by_hash@[g.hashes@[i]] == i); }
            if j < g.hashes@.len() { assert(g.hashes@[j] == hs[j]); assert(g.hashes@.contains(hs[j])); assert(g.nodes_by_hash@[g.hashes@[j]] == j); }
        }
    }
    lemma_vset_push(g.hashes@, c.hash);
    assert(vset(hs).subset_of(s));
}
// Edges in all = dependencies of all stored changes together
pub open spec fn total(hs: Seq<ChangeHash>) -> nat decreases hs.len() { if hs.len() == 0 { 0 } else { total(hs.drop_last()) + hdeps(hs.last()).len() } }
pub proof fn lemma_total(g: ChangeGraph) requires g_inv(g), ensures g.edges@.len() == total(g.hashes@), {
    lemma_total_at(g, g.hashes@.len() as int); assert(g.hashes@.take(g.hashes@.len() as int) =~= g.hashes@);
}
proof fn lemma_total_at(g: ChangeGraph, i: int) requires g_inv(g), 0 <= i <= g.hashes@.len(), ensures g.ends@[i] == total(g.hashes@.take(i)), decreases i, {
    if i > 0 {
        lemma_total_at(g, i - 1);
        assert(g.hashes@.take(i).drop_last() =~= g.hashes@.take(i - 1));
        assert(g_dep(g, i - 1, hdeps(g.hashes@[i - 1]).len() as int));
        assert(0 <= g.ends@[i - 1] <= g.ends@[i]);
    }
}
} // verus!
