// get_hashes_to_send: copy of rust/automerge/src/sync.rs (labelled changes), proved equal to the model's `hashes_to_send`.
// Separate module so that the std HashMap/HashSet axioms (module-level broadcast) do not affect the other proofs.
use vstd::prelude::*;
use std::collections::HashMap;
use std::collections::HashSet;
use crate::model as M;
use crate::model::vset;
use crate::conform::*;
verus! {
broadcast use {vstd::std_specs::hash::group_hash_axioms, vstd::seq_lib::group_seq_properties, vstd::seq::group_seq_axioms};

// ---- spec helpers for the proved get_hashes_to_send
pub open spec fn ghas(g: &Automerge, x: u64) -> bool { a_doc(*g).contains(x as int) }
pub open spec fn isdep(g: &Automerge, h: u64, d: u64) -> bool { a_deps(*g)(h as int).contains(d as int) }
pub open spec fn ganc(g: &Automerge, ls: Seq<u64>, x: u64) -> bool { M::closure(a_deps(*g), a_n(*g), vset(ls)).contains(x as int) }
pub open spec fn bh(b: BloomFilter, h: u64) -> bool { bloom_set(b).contains(h as int) }
pub open spec fn seed(g: &Automerge, ls: Seq<u64>, have: Seq<Have>, x: u64) -> bool {
    ghas(g, x) && !ganc(g, ls, x) && forall|k: int| 0 <= k < have.len() ==> !bh(have[k].bloom, x)
}
pub open spec fn mhas(m: Map<u64, Vec<u64>>, d: u64, h: u64) -> bool { m.contains_key(d) && m[d]@.contains(h) }
pub proof fn lemma_push_contains(s: Seq<u64>, x: u64)
    ensures forall|y: u64| #[trigger] s.push(x).contains(y) <==> (s.contains(y) || x == y)
{
    assert forall|y: u64| s.push(x).contains(y) implies (s.contains(y) || x == y) by {
        let i = choose|i: int| 0 <= i < s.push(x).len() && s.push(x)[i] == y;
        if i < s.len() { assert(s[i] == y); }
    }
    assert forall|y: u64| (s.contains(y) || x == y) implies s.push(x).contains(y) by {
        if s.contains(y) { let i = choose|i: int| 0 <= i < s.len() && s[i] == y; assert(s.push(x)[i] == y); }
        else { assert(s.push(x)[s.len() as int] == y); }
    }
}

impl Automerge {
    // PROVED [T8] (was external_body): copy of the real body, see the labelled changes; equals the model's `hashes_to_send`.
    // Precondition (new): every `last_sync` hash is an applied change (the caller establishes it from `!must_reset` and one `have`).
    // CHANGE S1: iterator/closure adaptors and `for` loops become `while` loops with indices; `HashSet<ChangeHash>` etc. use u64 (C1).
    // CHANGE S2: `bloom_filters` and the `last_sync_hashes` HashSet are dropped: a Vec of all last_sync hashes (duplicates allowed),
    //   and the blooms are read from `have[b].bloom` in the loop.
    // CHANGE S3: `dependents.entry(dep).or_default().push(hash)` becomes get + copy the Vec + push + insert.
    // CHANGE S4: the stack is seeded when a seed is inserted into `hashes_to_send`, not by iterating `hashes_to_send` afterwards.
    // CHANGE S5: the proof also needs `Ok(..)` wrapping; the function never returns Err (proved).
    // CHANGE [S6]: method form; `g` is `self`. Proved against the model's `hashes_to_send` (see the end of the body).
    pub fn get_hashes_to_send(&self, have: &[Have], need: &[ChangeHash]) -> (r: Result<Vec<ChangeHash>, AutomergeError>)
        requires a_wf(*self),
            forall|k: int, x: u64| 0 <= k < have@.len() && have@[k].last_sync@.contains(x) ==> a_doc(*self).contains(x as int),
        ensures r is Ok,
            r is Ok ==> vset(r->Ok_0@) == M::hashes_to_send(a_deps(*self), a_n(*self), a_doc(*self), abs_haves(have@), vset(need@)),
    {
    let g = self;
    // need filtered by has_change
    let mut need2: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < need.len()
        invariant 0 <= i <= need.len(), forall|x: u64| need2@.contains(x) <==> (exists|j: int| 0 <= j < i && need@[j] == x && ghas(g, x)),
        decreases need.len() - i
    {
        if g.has_change(&need[i]) { need2.push(need[i]); }
        i += 1;
    }
    assert(forall|x: u64| need@.contains(x) ==> exists|j: int| 0 <= j < need.len() && need@[j] == x);
    if have.len() == 0 {
        assert forall|x: u64| need2@.contains(x) implies need@.contains(x) by {
            let j = choose|j: int| 0 <= j < need.len() && need@[j] == x; assert(need@[j] == x);
        }
        proof {
            let d = a_deps(*g); let n = a_n(*g);
            assert forall|x: int| vset(need2@).contains(x) <==> vset(need@).intersect(a_doc(*g)).contains(x) by {
                if vset(need2@).contains(x) { let j = choose|j: int| 0 <= j < need2.len() && need2@[j] as int == x; assert(need2@.contains(need2@[j])); let j2 = choose|j2: int| 0 <= j2 < need.len() && need@[j2] == need2@[j]; assert(need@[j2] == need2@[j]); }
                if vset(need@).intersect(a_doc(*g)).contains(x) { let j = choose|j: int| 0 <= j < need.len() && need@[j] as int == x; assert(need@.contains(need@[j])); assert(need2@.contains(need@[j])); let j3 = choose|j3: int| 0 <= j3 < need2.len() && need2@[j3] == need@[j]; assert(need2@[j3] as int == x); }
            }
        }
        return Ok(need2);
    }
    // CHANGE S2
    let mut last_sync_hashes: Vec<u64> = Vec::new();
    let mut k: usize = 0;
    while k < have.len()
        invariant 0 <= k <= have.len(),
            forall|a: int, x: u64| 0 <= a < k && have[a].last_sync@.contains(x) ==> last_sync_hashes@.contains(x),
            forall|x: u64| last_sync_hashes@.contains(x) ==> exists|a: int| 0 <= a < k && have[a].last_sync@.contains(x),
        decreases have.len() - k
    {
        let mut m: usize = 0;
        while m < have[k].last_sync.len()
            invariant 0 <= k < have.len(), 0 <= m <= have[k as int].last_sync.len(),
                forall|a: int, x: u64| 0 <= a < k && have[a].last_sync@.contains(x) ==> last_sync_hashes@.contains(x),
                forall|j: int| 0 <= j < m ==> last_sync_hashes@.contains(have[k as int].last_sync@[j]),
                forall|x: u64| last_sync_hashes@.contains(x) ==> exists|a: int| 0 <= a <= k && have[a].last_sync@.contains(x),
            decreases have[k as int].last_sync.len() - m
        {
            last_sync_hashes.push(have[k].last_sync[m]);
            m += 1;
        }
        assert forall|x: u64| have[k as int].last_sync@.contains(x) implies last_sync_hashes@.contains(x) by {
            let j = choose|j: int| 0 <= j < have[k as int].last_sync.len() && have[k as int].last_sync@[j] == x;
            assert(have[k as int].last_sync@[j] == x);
        }
        k += 1;
    }
    let ghost ls = last_sync_hashes@;
    assert(forall|x: u64| ls.contains(x) ==> exists|a: int| 0 <= a < have@.len() && have@[a].last_sync@.contains(x));

    proof { assert(vset(last_sync_hashes@).subset_of(a_doc(*g))) by {
        assert forall|x: int| vset(last_sync_hashes@).contains(x) implies a_doc(*g).contains(x) by {
            let j = choose|j: int| 0 <= j < last_sync_hashes.len() && last_sync_hashes@[j] as int == x;
            assert(last_sync_hashes@.contains(last_sync_hashes@[j]));
            let a = choose|a: int| 0 <= a < have.len() && have[a].last_sync@.contains(last_sync_hashes@[j]);
            assert(have[a].last_sync@.contains(last_sync_hashes@[j]));
        } } }
    let hashes = g.change_graph.get_hashes(&last_sync_hashes);
    proof {
        assert forall|x: u64| hashes@.contains(x) <==> (ghas(g, x) && !ganc(g, ls, x)) by {
            if hashes@.contains(x) { let j = choose|j: int| 0 <= j < hashes.len() && hashes@[j] == x; assert(vset(hashes@).contains(x as int)); }
            if ghas(g, x) && !ganc(g, ls, x) { assert(vset(hashes@).contains(x as int)); let j = choose|j: int| 0 <= j < hashes.len() && hashes@[j] as int == x as int; assert(hashes@[j] == x); }
        }
    }
    let mut dependents: HashMap<u64, Vec<u64>> = HashMap::new();
    let mut hashes_to_send: HashSet<u64> = HashSet::new();
    let mut stack: Vec<u64> = Vec::new();

    let mut i: usize = 0;
    while i < hashes.len()
        invariant 0 <= i <= hashes.len(), a_wf(*g),
            forall|x: u64| hashes@.contains(x) <==> (ghas(g, x) && !ganc(g, ls, x)),
            // ghost edge list (d, h): h in get_hashes and d in deps(h); mirrors the dependents map
            forall|d: u64, h: u64| #[trigger] mhas(dependents@, d, h) ==> hashes@.contains(h) && isdep(g, h, d),
            forall|j: int, d: u64| 0 <= j < i && #[trigger] isdep(g, hashes@[j], d) ==> mhas(dependents@, d, hashes@[j]),
            // seeds so far
            forall|x: u64| hashes_to_send@.contains(x) ==> hashes@.contains(x) && seed(g, ls, have@, x),
            forall|j: int| 0 <= j < i && seed(g, ls, have@, hashes@[j]) ==> hashes_to_send@.contains(hashes@[j]),
            forall|x: u64| stack@.contains(x) <==> hashes_to_send@.contains(x),
        decreases hashes.len() - i
    {
        let hash = hashes[i];
        assert(hashes@.contains(hash));
        assert(ghas(g, hash));
        let ds = g.change_graph.deps(&hash);
        let mut n: usize = 0;
        while n < ds.len()
            invariant 0 <= n <= ds.len(), i < hashes.len(), hash == hashes@[i as int], vset(ds@) == a_deps(*g)(hash as int),
                forall|d: u64, h: u64| #[trigger] mhas(dependents@, d, h) ==> hashes@.contains(h) && isdep(g, h, d),
                forall|j: int, d: u64| 0 <= j < i && #[trigger] isdep(g, hashes@[j], d) ==> mhas(dependents@, d, hashes@[j]),
                forall|q: int| 0 <= q < n ==> mhas(dependents@, ds@[q], hash),
            decreases ds.len() - n
        {
            let dep = ds[n];
            assert(vset(ds@).contains(dep as int));
            assert(isdep(g, hash, dep));
            let mut v: Vec<u64> = Vec::new();
            let ghost before = dependents@;
            let ghost oldv: Seq<u64> = if before.contains_key(dep) { before[dep]@ } else { Seq::empty() };
            if let Some(old) = dependents.get(&dep) { v.extend_from_slice(old.as_slice()); assert(v@ == before[dep]@); }
            else { assert(!before.contains_key(dep)); }
            assert(v@ == oldv);
            v.push(hash);
            dependents.insert(dep, v);
            assert(dependents@ == before.insert(dep, v));
            assert(v@ == oldv.push(hash));
            proof { lemma_push_contains(oldv, hash); }
            assert(hashes@.contains(hash));
            assert(isdep(g, hash, dep));
            assert(hashes@.contains(hash));
            assert forall|d: u64, h: u64| #[trigger] mhas(dependents@, d, h) <==> (mhas(before, d, h) || (d == dep && h == hash)) by {
                if d == dep { assert(dependents@[dep]@ == oldv.push(hash)); }
            }
            assert(isdep(g, hash, dep));
            assert(mhas(dependents@, dep, hash));
            assert forall|d: u64, h: u64| #[trigger] mhas(dependents@, d, h) implies hashes@.contains(h) && isdep(g, h, d) by {
                if mhas(before, d, h) {} else { assert(d == dep && h == hash); assert(isdep(g, hash, dep)); }
            }
            n += 1;
        }
        let mut all_reject = true;
        let mut b: usize = 0;
        while b < have.len()
            invariant 0 <= b <= have.len(), all_reject <==> forall|k: int| 0 <= k < b ==> !bh(have[k].bloom, hash),
            decreases have.len() - b
        {
            if have[b].bloom.contains_hash(&hash) { all_reject = false; }
            b += 1;
        }
        if all_reject {
            assert(hashes@.contains(hash));
            assert(seed(g, ls, have@, hash));
            let ghost st1 = stack@;
            if hashes_to_send.insert(hash) { stack.push(hash); }
            proof { lemma_push_contains(st1, hash); }
        }
        i += 1;
    }
    // closure loop (dependents of anything sent are sent)
    assert(i == hashes.len());
    proof {
        assert forall|x: u64| seed(g, ls, have@, x) implies hashes_to_send@.contains(x) by {
            assert(hashes@.contains(x));
            let j = choose|j: int| 0 <= j < hashes.len() && hashes@[j] == x;
            assert(hashes@[j] == x);
        }
        assert forall|x: u64| need2@.contains(x) <==> (need@.contains(x) && ghas(g, x)) by {
            if need@.contains(x) && ghas(g, x) {
                let j = choose|j: int| 0 <= j < need.len() && need@[j] == x;
                assert(need@[j] == x);
            }
        }
    }
    proof {
        assert forall|h: u64, d: u64| hashes@.contains(h) && isdep(g, h, d) implies mhas(dependents@, d, h) by {
            let j = choose|j: int| 0 <= j < hashes.len() && hashes@[j] == h;
            assert(hashes@[j] == h && isdep(g, hashes@[j], d));
        }
        assert forall|x: u64| stack@.contains(x) implies hashes_to_send@.contains(x) by {}
        assert forall|x: u64| hashes_to_send@.contains(x) implies hashes@.contains(x) && (seed(g, ls, have@, x) || exists|d: u64| isdep(g, x, d) && #[trigger] hashes_to_send@.contains(d)) by {}
        assert forall|x: u64, h: u64| hashes_to_send@.contains(x) && !stack@.contains(x) && hashes@.contains(h) && isdep(g, h, x) implies hashes_to_send@.contains(h) by {}
    }
    let ghost hset = hashes@.to_set();
    proof { vstd::set_lib::lemma_len_subset(hashes_to_send@, hset); } // CHANGE P2
    while stack.len() > 0
        invariant a_wf(*g), hset == hashes@.to_set(),
            forall|x: u64| hashes@.contains(x) <==> (ghas(g, x) && !ganc(g, ls, x)),
            forall|d: u64, h: u64| #[trigger] mhas(dependents@, d, h) ==> hashes@.contains(h) && isdep(g, h, d),
            forall|h: u64, d: u64| hashes@.contains(h) && isdep(g, h, d) ==> mhas(dependents@, d, h),
            forall|x: u64| hashes_to_send@.contains(x) ==> hashes@.contains(x) && (seed(g, ls, have@, x) || exists|d: u64| isdep(g, x, d) && #[trigger] hashes_to_send@.contains(d)),
            forall|x: u64| seed(g, ls, have@, x) ==> hashes_to_send@.contains(x),
            forall|x: u64| stack@.contains(x) ==> hashes_to_send@.contains(x),
            forall|x: u64, h: u64| #![trigger hashes_to_send@.contains(x), hashes_to_send@.contains(h)]
                hashes_to_send@.contains(x) && !stack@.contains(x) && hashes@.contains(h) && isdep(g, h, x) ==> hashes_to_send@.contains(h),
            hashes_to_send@.len() <= hset.len(), // CHANGE P2 (ghost): bound for the decreases measure
        decreases hset.len() - hashes_to_send@.len(), stack.len()
    {
        let ghost st0 = stack@;
        let hash = stack.pop().unwrap();
        assert(st0.last() == hash && st0.contains(hash));
        assert(stack@ == st0.drop_last());
        assert forall|x: u64| stack@.contains(x) implies st0.contains(x) by {
            let q = choose|q: int| 0 <= q < stack@.len() && stack@[q] == x;
            assert(st0[q] == x);
        }
        assert(hashes_to_send@.contains(hash));
        // CHANGE P1 (ghost only): explicit instantiation of the stack invariant on the pre-pop stack
        assert forall|x: u64| stack@.contains(x) implies hashes_to_send@.contains(x) by { assert(st0.contains(x)); }
        proof {
            vstd::set_lib::lemma_len_subset(hashes_to_send@, hset);
            assert(forall|x: u64| hashes_to_send@.contains(x) ==> hset.contains(x));
        }
        let ghost base = stack@.len() as int;
        let ghost slen0 = hashes_to_send@.len() as int;
        if let Some(deps) = dependents.get(&hash) {
            let mut m: usize = 0;
            proof {
                assert forall|n: int| 0 <= n < deps.len() implies hashes@.contains(#[trigger] deps@[n]) && isdep(g, deps@[n], hash) by {
                    assert(dependents@[hash]@.contains(deps@[n]));
                    assert(mhas(dependents@, hash, deps@[n]));
                }
            }
            while m < deps.len()
                invariant 0 <= m <= deps.len(), a_wf(*g), hset == hashes@.to_set(), deps@ == dependents@[hash]@, dependents@.contains_key(hash),
                    forall|x: u64| hashes@.contains(x) <==> (ghas(g, x) && !ganc(g, ls, x)),
                    forall|n: int| 0 <= n < deps.len() ==> hashes@.contains(#[trigger] deps@[n]) && isdep(g, deps@[n], hash),
                    forall|d: u64, h: u64| #[trigger] mhas(dependents@, d, h) ==> hashes@.contains(h) && isdep(g, h, d),
                    forall|h: u64, d: u64| hashes@.contains(h) && isdep(g, h, d) ==> mhas(dependents@, d, h),
                    stack@.len() + slen0 <= base + hashes_to_send@.len(),
                    hashes_to_send@.contains(hash),
                    forall|x: u64| hashes_to_send@.contains(x) ==> hashes@.contains(x) && (seed(g, ls, have@, x) || exists|d: u64| isdep(g, x, d) && #[trigger] hashes_to_send@.contains(d)),
                    forall|x: u64| seed(g, ls, have@, x) ==> hashes_to_send@.contains(x),
                    forall|x: u64| stack@.contains(x) ==> hashes_to_send@.contains(x),
                    forall|q: int| 0 <= q < m ==> hashes_to_send@.contains(deps@[q]),
                    forall|x: u64, h: u64| #![trigger hashes_to_send@.contains(x), hashes_to_send@.contains(h)]
                        hashes_to_send@.contains(x) && x != hash && !stack@.contains(x) && hashes@.contains(h) && isdep(g, h, x) ==> hashes_to_send@.contains(h),
                    // measure helper
                    hashes_to_send@.len() >= slen0, // CHANGE P4 (ghost): sent set only grows
                decreases deps.len() - m
            {
                let h2 = deps[m];
                let ghost old = hashes_to_send@;
                assert forall|x: u64| old.contains(x) implies hashes@.contains(x) && (seed(g, ls, have@, x) || exists|d: u64| isdep(g, x, d) && old.contains(d)) by {}
                assert(mhas(dependents@, hash, deps@[m as int]));
                let ghost st1 = stack@;
                if hashes_to_send.insert(h2) { stack.push(h2); }
                proof { lemma_push_contains(st1, h2); }
                assert(hashes_to_send@ == old.insert(h2));
                assert(old.finite());
                assert(!old.contains(h2) ==> hashes_to_send@.len() == old.len() + 1);
                assert(old.contains(h2) ==> hashes_to_send@.len() == old.len());
                assert(hashes@.contains(h2));
                assert(isdep(g, h2, hash));
                assert(hashes_to_send@.contains(h2) && hashes_to_send@.contains(hash));
                // CHANGE P3 (ghost): witness for the "has a dep in sent set" invariant
                assert(exists|d: u64| isdep(g, h2, d) && #[trigger] hashes_to_send@.contains(d));
                assert forall|x: u64| hashes_to_send@.contains(x) implies hashes@.contains(x) && (seed(g, ls, have@, x) || exists|d: u64| isdep(g, x, d) && #[trigger] hashes_to_send@.contains(d)) by {
                    if x != h2 {
                        assert(old.contains(x));
                        if !seed(g, ls, have@, x) {
                            assert(exists|d: u64| isdep(g, x, d) && old.contains(d));
                            let d = choose|d: u64| isdep(g, x, d) && old.contains(d);
                            assert(isdep(g, x, d) && hashes_to_send@.contains(d));
                        }
                    }
                }
                m += 1;
            }
            proof {
                assert forall|h: u64| hashes@.contains(h) && isdep(g, h, hash) implies hashes_to_send@.contains(h) by {
                    assert(mhas(dependents@, hash, h));
                    assert(dependents@[hash]@.contains(h));
                }
                assert(hashes_to_send@.len() > slen0 || stack@.len() <= base);
            }
            proof { vstd::set_lib::lemma_len_subset(hashes_to_send@, hset); }
            assert(hashes_to_send@.len() > slen0 || stack@.len() < st0.len());
        } else {
            proof {
                assert forall|h: u64| hashes@.contains(h) && isdep(g, h, hash) implies false by {
                    let j = choose|j: int| 0 <= j < hashes.len() && hashes@[j] == h;
                    assert(hashes@[j] == h);
                    assert(isdep(g, hashes@[j], hash));
                    assert(mhas(dependents@, hash, h));
                }
                assert(stack@.len() < st0.len());
                assert(hashes_to_send@.len() == slen0);
            }
        }
        assert(hashes_to_send@.len() <= hset.len());
        assert(hset.len() - hashes_to_send@.len() < hset.len() - slen0 || (hashes_to_send@.len() == slen0 && stack@.len() < st0.len()));
    }
    proof {
        vstd::set_lib::lemma_len_subset(hashes_to_send@, hset);
    }
    // result assembly
    let mut final_hashes: Vec<u64> = Vec::new();
    let mut a: usize = 0;
    while a < need2.len()
        invariant 0 <= a <= need2.len(),
            forall|x: u64| final_hashes@.contains(x) <==> (exists|j: int| 0 <= j < a && need2@[j] == x && !hashes_to_send@.contains(x)),
        decreases need2.len() - a
    {
        if !hashes_to_send.contains(&need2[a]) { final_hashes.push(need2[a]); }
        a += 1;
    }
    let mut c: usize = 0;
    while c < hashes.len()
        invariant 0 <= c <= hashes.len(),
            forall|x: u64| final_hashes@.contains(x) <==> ((need2@.contains(x) && !hashes_to_send@.contains(x)) || (exists|j: int| 0 <= j < c && hashes@[j] == x && hashes_to_send@.contains(x))),
        decreases hashes.len() - c
    {
        if hashes_to_send.contains(&hashes[c]) { final_hashes.push(hashes[c]); }
        c += 1;
    }
    proof {
        let s = hashes_to_send@;
        let d = a_deps(*g); let n = a_n(*g); let doc = a_doc(*g);
        let l = vset(ls);
        let hs = doc.difference(M::closure(d, n, l));
        let si = ISet::new(|x: int| exists|y: u64| s.contains(y) && y as int == x);
        let miss = ISet::new(|x: int| exists|y: u64| y as int == x && seed(g, ls, have@, y));
        assert(l.subset_of(doc)) by {
            assert forall|x: int| l.contains(x) implies doc.contains(x) by {
                let j = choose|j: int| 0 <= j < ls.len() && ls[j] as int == x;
                assert(ls.contains(ls[j]));
                let a = choose|a: int| 0 <= a < have@.len() && have@[a].last_sync@.contains(ls[j]);
                assert(have@[a].last_sync@.contains(ls[j]));
                assert(a_doc(*g).contains(ls[j] as int));
            }
        }
        // every element of hs is (the value of) a u64 in `hashes`
        assert forall|x: int| hs.contains(x) implies exists|y: u64| y as int == x && hashes@.contains(y) by {
            assert(vset(hashes@).contains(x));
            let j = choose|j: int| 0 <= j < hashes.len() && hashes@[j] as int == x;
            assert(hashes@.contains(hashes@[j]));
        }
        assert forall|x: u64| hs.contains(x as int) <==> hashes@.contains(x) by {
            if hashes@.contains(x) { assert(ghas(g, x) && !ganc(g, ls, x)); }
        }
        let mmiss = ISet::new(|h: int| hs.contains(h) && forall|i: int| 0 <= i < have@.len() ==> !(#[trigger] abs_haves(have@)[i].bloom.contains(h)));
        assert(mmiss =~= miss) by {
            assert forall|h: int| mmiss.contains(h) implies miss.contains(h) by {
                let y = choose|y: u64| y as int == h && hashes@.contains(y);
                assert(seed(g, ls, have@, y)) by {
                    assert forall|k: int| 0 <= k < have@.len() implies !bh(have@[k].bloom, y) by { assert(!abs_haves(have@)[k].bloom.contains(h)); }
                }
            }
            assert forall|h: int| miss.contains(h) implies mmiss.contains(h) by {
                let y = choose|y: u64| y as int == h && seed(g, ls, have@, y);
                assert(hashes@.contains(y));
                assert forall|i: int| 0 <= i < have@.len() implies !(#[trigger] abs_haves(have@)[i].bloom.contains(h)) by { assert(!bh(have@[i].bloom, y)); }
            }
        }
        assert(M::all_last_sync(abs_haves(have@)) =~= l) by {
            assert forall|x: int| M::all_last_sync(abs_haves(have@)).contains(x) implies l.contains(x) by {
                let a = choose|a: int| 0 <= a < have@.len() && abs_haves(have@)[a].last_sync.contains(x);
                assert(vset(have@[a].last_sync@).contains(x));
                let j = choose|j: int| 0 <= j < have@[a].last_sync@.len() && have@[a].last_sync@[j] as int == x;
                assert(have@[a].last_sync@.contains(have@[a].last_sync@[j]));
                let j2 = choose|j2: int| 0 <= j2 < ls.len() && ls[j2] == have@[a].last_sync@[j];
                assert(ls[j2] as int == x);
            }
            assert forall|x: int| l.contains(x) implies M::all_last_sync(abs_haves(have@)).contains(x) by {
                let j = choose|j: int| 0 <= j < ls.len() && ls[j] as int == x;
                assert(ls.contains(ls[j]));
                let a = choose|a: int| 0 <= a < have@.len() && have@[a].last_sync@.contains(ls[j]);
                let j2 = choose|j2: int| 0 <= j2 < have@[a].last_sync@.len() && have@[a].last_sync@[j2] == ls[j];
                assert(abs_haves(have@)[a].last_sync.contains(x));
            }
        }
        assert(si.subset_of(hs)) by {
            assert forall|x: int| si.contains(x) implies hs.contains(x) by {
                let y = choose|y: u64| s.contains(y) && y as int == x;
                assert(hashes@.contains(y));
            }
        }
        assert(miss.subset_of(hs)) by {
            assert forall|x: int| miss.contains(x) implies hs.contains(x) by {
                let y = choose|y: u64| y as int == x && seed(g, ls, have@, y);
            }
        }
        assert(miss.subset_of(si)) by {
            assert forall|x: int| miss.contains(x) implies si.contains(x) by {
                let y = choose|y: u64| y as int == x && seed(g, ls, have@, y);
                assert(s.contains(y));
            }
        }
        assert forall|x: int, y: int| si.contains(x) && hs.contains(y) && #[trigger] d(y).contains(x) implies si.contains(y) by {
            let xs = choose|xs: u64| s.contains(xs) && xs as int == x;
            let ys = choose|ys: u64| ys as int == y && hashes@.contains(ys);
            assert(isdep(g, ys, xs));
            assert(s.contains(ys));
        }
        assert forall|y: int| si.contains(y) implies miss.contains(y) || exists|z: int| #[trigger] d(y).contains(z) && si.contains(z) by {
            let ys = choose|ys: u64| s.contains(ys) && ys as int == y;
            assert(hashes@.contains(ys));
            if !seed(g, ls, have@, ys) {
                let dd = choose|dd: u64| isdep(g, ys, dd) && s.contains(dd);
                assert(d(y).contains(dd as int) && si.contains(dd as int));
            } else { assert(miss.contains(y)); }
        }
        lemma_sent_eq(d, n, doc, l, miss, si);
        assert(si =~= m_sent(d, n, doc, l, miss));
        assert(vset(final_hashes@) =~= M::hashes_to_send(d, n, doc, abs_haves(have@), vset(need@))) by {
            assert(abs_haves(have@).len() == have@.len());
            assert(have@.len() != 0);
            assert forall|x: int| vset(final_hashes@).contains(x) implies M::hashes_to_send(d, n, doc, abs_haves(have@), vset(need@)).contains(x) by {
                let j = choose|j: int| 0 <= j < final_hashes.len() && final_hashes@[j] as int == x;
                let xs = final_hashes@[j];
                assert(final_hashes@.contains(xs));
                if s.contains(xs) { assert(si.contains(x)); assert(m_sent(d, n, doc, l, miss).contains(x)); }
                else { assert(vset(need@).contains(x)); }
            }
            assert forall|x: int| M::hashes_to_send(d, n, doc, abs_haves(have@), vset(need@)).contains(x) implies vset(final_hashes@).contains(x) by {
                if vset(need@).intersect(doc).contains(x) {
                    let j = choose|j: int| 0 <= j < need.len() && need@[j] as int == x;
                    assert(need@.contains(need@[j]) && ghas(g, need@[j]));
                    let xs = need@[j];
                    assert(final_hashes@.contains(xs));
                    let j2 = choose|j2: int| 0 <= j2 < final_hashes.len() && final_hashes@[j2] == xs;
                } else {
                    assert(m_sent(d, n, doc, l, miss).contains(x));
                    assert(si.contains(x));
                    let xs = choose|xs: u64| s.contains(xs) && xs as int == x;
                    assert(final_hashes@.contains(xs));
                    let j2 = choose|j2: int| 0 <= j2 < final_hashes.len() && final_hashes@[j2] == xs;
                }
            }
        }
    }
    Ok(final_hashes)
    }
}
}
