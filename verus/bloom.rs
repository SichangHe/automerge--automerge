// Copy of rust/automerge/src/sync/bloom.rs (core), with labelled changes; origin: vlm41_tract/verus/bloom1.rs, re-verified here.
// Proved: under wf() no panic/overflow, and no false negatives (from_hashes(hs) contains every h in hs).
// Diff against the original is checked by check_diff.py (expected_diff.txt).
use vstd::prelude::*;
use crate::hash::*;
verus! {
pub struct BloomFilter { pub num_entries: u32, pub num_bits_per_entry: u32, pub num_probes: u32, pub bits: Vec<u8> }

// CHANGE 1: u32::from_le_bytes unsupported -> explicit shifts (same value)
pub open spec fn le_spec(a: u8, b: u8, c: u8, d: u8) -> u32
{ (a as u32) | ((b as u32) << 8u32) | ((c as u32) << 16u32) | ((d as u32) << 24u32) }
fn le(a: u8, b: u8, c: u8, d: u8) -> (r: u32) ensures r == le_spec(a, b, c, d)
{ (a as u32) | ((b as u32) << 8u32) | ((c as u32) << 16u32) | ((d as u32) << 24u32) }

pub open spec fn st(x0: int, y0: int, z: int, m: int, i: nat) -> (int, int) decreases i {
    if i == 0 { (x0, y0) } else { let p = st(x0, y0, z, m, (i - 1) as nat); ((p.0 + p.1) % m, (p.1 + z) % m) }
}
pub open spec fn modulo(bits: Seq<u8>) -> int { 8 * bits.len() as int }
pub open spec fn nprobes(n: u32) -> nat { if n == 0 { 1 } else { n as nat } }
pub open spec fn probe(h: [u8; 32], n: u32, bits: Seq<u8>, i: nat) -> int {
    let m = modulo(bits);
    st(le_spec(h[0], h[1], h[2], h[3]) as int % m, le_spec(h[4], h[5], h[6], h[7]) as int % m,
       le_spec(h[8], h[9], h[10], h[11]) as int % m, m, i).0
}
pub open spec fn mask(k: u8) -> u8 { (1u8 << k) as u8 }
pub open spec fn bit(bits: Seq<u8>, p: int) -> bool { bits[p / 8] & mask((p % 8) as u8) != 0 }
pub open spec fn contains(h: [u8; 32], n: u32, bits: Seq<u8>) -> bool {
    forall|i: nat| i < nprobes(n) ==> bit(bits, #[trigger] probe(h, n, bits, i))
}

proof fn lemma_st_bounds(x0: int, y0: int, z: int, m: int, i: nat)
    requires m > 0, 0 <= x0 < m, 0 <= y0 < m, 0 <= z < m
    ensures 0 <= st(x0, y0, z, m, i).0 < m, 0 <= st(x0, y0, z, m, i).1 < m
    decreases i
{ if i > 0 { lemma_st_bounds(x0, y0, z, m, (i - 1) as nat); } }

proof fn lemma_split(probe: usize, idx: usize, k: u8)
    requires idx == probe >> 3, k == (probe & 7) as u8
    ensures idx as int == probe as int / 8, k < 8, k == ((probe as int % 8) as u8)
{
    assert(idx == probe / 8 && (k as usize) == probe % 8 && k < 8) by (bit_vector) requires idx == probe >> 3, k == (probe & 7) as u8;
}
// what the sync code relies on: the filter as a set of model changes
pub open spec fn bloom_ok(b: BloomFilter) -> bool { b.num_entries != 0 ==> b.wf() }
pub open spec fn has(b: BloomFilter, h: ChangeHash) -> bool { b.num_entries != 0 && b.contains_hash_spec(&h) }
pub open spec fn bloom_set(b: BloomFilter) -> ISet<int> { ISet::new(|x: int| exists|h: ChangeHash| #[trigger] has(b, h) && rank(h) == x) }
pub broadcast proof fn lemma_bloom_set(b: BloomFilter, h: ChangeHash) ensures #[trigger] bloom_set(b).contains(rank(h)) == has(b, h)
{ broadcast use lemma_rank_inj; }
impl BloomFilter {
    // CHANGE 7: Default impl written as an inherent fn (consts inlined); proves the default filter contains nothing.
    pub fn default() -> (r: Self) ensures r.num_entries == 0, bloom_ok(r), bloom_set(r) == ISet::<int>::empty() {
        proof { assert forall|b: BloomFilter| b.num_entries == 0 implies #[trigger] bloom_set(b) =~= ISet::<int>::empty() by { } }
        BloomFilter { num_entries: 0, num_bits_per_entry: 10, num_probes: 7, bits: Vec::new() }
    }
    // the precondition the real code silently needs (CHANGE 2: added as requires)
    pub open spec fn wf(&self) -> bool { 0 < self.bits.len() <= 0x1000_0000 }

    fn get_probes(&self, hash: &ChangeHash) -> (probes: Vec<u32>)
        requires self.wf()
        ensures probes.len() == nprobes(self.num_probes),
            forall|i: int| 0 <= i < probes.len() ==> probes[i] as int == probe(hash.0, self.num_probes, self.bits@, i as nat)
                && (probes[i] as int) < modulo(self.bits@)
    {
        let hash_bytes = hash.0;
        let modulo = 8 * self.bits.len() as u32;
        let mut x = le(hash_bytes[0], hash_bytes[1], hash_bytes[2], hash_bytes[3]) % modulo;
        let mut y = le(hash_bytes[4], hash_bytes[5], hash_bytes[6], hash_bytes[7]) % modulo;
        let z = le(hash_bytes[8], hash_bytes[9], hash_bytes[10], hash_bytes[11]) % modulo;
        let ghost (x0, y0, m) = (x as int, y as int, modulo as int);
        // CHANGE 3: Vec::with_capacity -> Vec::new; for 1..n -> while
        let mut probes = Vec::new();
        probes.push(x);
        let mut i: u32 = 1;
        while i < self.num_probes
            invariant self.wf(), m == modulo as int, m == 8 * self.bits.len(), 1 <= i, i <= nprobes(self.num_probes),
                x0 == le_spec(hash.0[0], hash.0[1], hash.0[2], hash.0[3]) as int % m,
                y0 == le_spec(hash.0[4], hash.0[5], hash.0[6], hash.0[7]) as int % m,
                z == le_spec(hash.0[8], hash.0[9], hash.0[10], hash.0[11]) % modulo, hash_bytes == hash.0,
                (x as int, y as int) == st(x0, y0, z as int, m, (i - 1) as nat), probes.len() == i,
                0 <= x0 < m, 0 <= y0 < m, z < modulo,
                forall|j: int| 0 <= j < i ==> probes[j] as int == st(x0, y0, z as int, m, j as nat).0 && (probes[j] as int) < m,
            decreases self.num_probes - i
        {
            proof { lemma_st_bounds(x0, y0, z as int, m, (i - 1) as nat); }
            x = (x + y) % modulo;
            y = (y + z) % modulo;
            probes.push(x);
            proof { lemma_st_bounds(x0, y0, z as int, m, i as nat); }
            i = i + 1;
        }
        probes
    }

    fn set_bit(&mut self, probe: usize)
        ensures final(self).bits.len() == old(self).bits.len(), final(self).num_probes == old(self).num_probes,
            final(self).num_entries == old(self).num_entries,
            probe < 8 * final(self).bits.len() ==> bit(final(self).bits@, probe as int),
            forall|p: int| 0 <= p < 8 * final(self).bits.len() && bit(old(self).bits@, p) ==> bit(final(self).bits@, p)
    {
        // CHANGE 4: get_mut -> index + set (same semantics)
        let idx = probe >> 3;
        let k = (probe & 7) as u8;
        proof { lemma_split(probe, idx, k); }
        if idx < self.bits.len() {
            let b = self.bits[idx];
            let nb = b | (1u8 << k);
            assert(nb == b | mask(k));
            proof {
                assert(nb & mask(k) != 0) by (bit_vector) requires nb == b | mask(k), k < 8;
                assert forall|kk: u8| kk < 8 && b & mask(kk) != 0 implies nb & mask(kk) != 0 by {
                    assert(nb & mask(kk) != 0) by (bit_vector) requires nb == b | mask(k), b & mask(kk) != 0;
                }
            }
            self.bits.set(idx, nb);
            proof {
                assert forall|p: int| 0 <= p < 8 * self.bits.len() && bit(old(self).bits@, p) implies bit(self.bits@, p) by {
                    if p / 8 != idx as int {} else { let kk = (p % 8) as u8; assert(kk < 8); }
                }
            }
        }
    }

    fn get_bit(&self, probe: usize) -> (r: Option<u8>)
        ensures probe < 8 * self.bits.len() ==> (r.is_some() && (r.unwrap() != 0 <==> bit(self.bits@, probe as int)))
    {
        let idx = probe >> 3;
        let k = (probe & 7) as u8;
        proof { lemma_split(probe, idx, k); }
        if idx < self.bits.len() {
            let r = self.bits[idx] & (1u8 << k);
            assert(r == self.bits@[idx as int] & mask(k));
            Some(r)
        } else { None }
    }

    fn add_hash(&mut self, hash: &ChangeHash)
        requires old(self).wf()
        ensures final(self).wf(), final(self).bits.len() == old(self).bits.len(), final(self).num_probes == old(self).num_probes,
            final(self).num_entries == old(self).num_entries,
            contains(hash.0, final(self).num_probes, final(self).bits@),
            forall|h: [u8; 32]| contains(h, old(self).num_probes, old(self).bits@) ==> contains(h, final(self).num_probes, final(self).bits@)
    {
        let probes = self.get_probes(hash);
        let ghost old_bits = self.bits@;
        let mut j: usize = 0;
        while j < probes.len()
            invariant self.wf(), self.bits.len() == old_bits.len(), self.num_probes == old(self).num_probes,
                self.num_entries == old(self).num_entries, old_bits == old(self).bits@,
                probes.len() == nprobes(self.num_probes),
                forall|i: int| 0 <= i < probes.len() ==> probes[i] as int == probe(hash.0, self.num_probes, old_bits, i as nat) && (probes[i] as int) < modulo(old_bits),
                forall|i: int| 0 <= i < j ==> bit(self.bits@, probes[i] as int),
                forall|p: int| 0 <= p < 8 * old_bits.len() && bit(old_bits, p) ==> bit(self.bits@, p),
            decreases probes.len() - j
        {
            self.set_bit(probes[j] as usize);
            j = j + 1;
        }
        proof {
            assert forall|i: nat| i < nprobes(self.num_probes) implies bit(self.bits@, #[trigger] probe(hash.0, self.num_probes, self.bits@, i)) by {
                assert(probes[i as int] as int == probe(hash.0, self.num_probes, old_bits, i));
            }
            assert forall|h: [u8; 32]| contains(h, old(self).num_probes, old_bits) implies contains(h, self.num_probes, self.bits@) by {
                assert forall|i: nat| i < nprobes(self.num_probes) implies bit(self.bits@, #[trigger] probe(h, self.num_probes, self.bits@, i)) by {
                    let pr = probe(h, self.num_probes, old_bits, i);
                    assert(bit(old_bits, pr));
                    let m = modulo(old_bits);
                    lemma_st_bounds(le_spec(h[0], h[1], h[2], h[3]) as int % m, le_spec(h[4], h[5], h[6], h[7]) as int % m,
                        le_spec(h[8], h[9], h[10], h[11]) as int % m, m, i);
                }
            }
        }
    }

    pub fn contains_hash(&self, hash: &ChangeHash) -> (r: bool)
        requires self.num_entries != 0 ==> self.wf()   // CHANGE 2 again: the real code lacks this
        ensures self.num_entries != 0 ==> (r <==> contains(hash.0, self.num_probes, self.bits@)), self.num_entries == 0 ==> !r,
            r == bloom_set(*self).contains(rank(*hash)),
    {
        broadcast use lemma_bloom_set;
        if self.num_entries == 0 { false } else {
            let probes = self.get_probes(hash);
            let mut j: usize = 0;
            while j < probes.len()
                invariant self.wf(), probes.len() == nprobes(self.num_probes),
                    forall|i: int| 0 <= i < probes.len() ==> probes[i] as int == probe(hash.0, self.num_probes, self.bits@, i as nat) && (probes[i] as int) < modulo(self.bits@),
                    forall|i: int| 0 <= i < j ==> bit(self.bits@, probes[i] as int),
                decreases probes.len() - j
            {
                if let Some(bit) = self.get_bit(probes[j] as usize) {
                    if bit == 0 {
                        assert(!crate::bloom::bit(self.bits@, probe(hash.0, self.num_probes, self.bits@, j as nat)));
                        assert(has(*self, *hash) == false);
                        proof { lemma_bloom_set(*self, *hash); }
                        return false;
                    }
                }
                j = j + 1;
            }
            assert forall|i: nat| i < nprobes(self.num_probes) implies bit(self.bits@, #[trigger] probe(hash.0, self.num_probes, self.bits@, i)) by {
                assert(probes[i as int] as int == probe(hash.0, self.num_probes, self.bits@, i));
            }
            true
        }
    }

    // CHANGE 5: generic ExactSizeIterator<Borrow<ChangeHash>> -> &Vec<ChangeHash>
    // CHANGE 6: bits_capacity f64 ceil -> integer ceil; size cap as precondition
    pub fn from_hashes(hashes: &Vec<ChangeHash>) -> (f: Self)
        requires hashes.len() <= 0x0CCC_CCCC
        ensures hashes.len() > 0 ==> f.num_entries != 0, bloom_ok(f), vset(hashes@).subset_of(bloom_set(f)),
            forall|i: int| 0 <= i < hashes.len() ==> f.contains_hash_spec(&hashes[i])
    {
        let num_entries = hashes.len() as u32;
        let num_bits_per_entry: u32 = 10;
        let num_probes: u32 = 7;
        let cap = ((num_entries as u64 * num_bits_per_entry as u64 + 7) / 8) as usize;
        assert(num_entries > 0 ==> 0 < cap <= 0x1000_0000) by (nonlinear_arith) requires cap == (num_entries as u64 * 10 + 7) / 8, num_entries <= 0x0CCC_CCCC;
        let bits = vec![0u8; cap];
        let mut filter = Self { num_entries, num_bits_per_entry, num_probes, bits };
        
        let mut i: usize = 0;
        while i < hashes.len()
            invariant hashes.len() > 0 ==> filter.wf() && filter.num_entries != 0, filter.num_probes == 7, hashes.len() == 0 ==> filter.num_entries == 0,
                forall|k: int| 0 <= k < i ==> filter.contains_hash_spec(&hashes[k]),
            decreases hashes.len() - i
        {
            filter.add_hash(&hashes[i]);
            i = i + 1;
        }
        proof {
            assert forall|x: int| vset(hashes@).contains(x) implies bloom_set(filter).contains(x) by {
                let k = choose|k: int| 0 <= k < hashes.len() && rank(#[trigger] hashes@[k]) == x;
                assert(has(filter, hashes@[k]));
            }
        }
        filter
    }

    pub open spec fn contains_hash_spec(&self, h: &ChangeHash) -> bool { contains(h.0, self.num_probes, self.bits@) }
}

// no false negatives, end to end through the exec functions
fn no_false_negatives(hashes: &Vec<ChangeHash>, i: usize)
    requires 0 < hashes.len() <= 0x0CCC_CCCC, i < hashes.len()
{
    let f = BloomFilter::from_hashes(hashes);
    let r = f.contains_hash(&hashes[i]);
    assert(r);
}
}
