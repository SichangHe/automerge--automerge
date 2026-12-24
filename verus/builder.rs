// ChunkList (sync.rs) and MessageBuilder (sync/message_builder.rs), copied and proved.
//
// What is still trusted is one fact about the byte format (axiom_bytes): the raw bytes of valid changes, written one
// after another, parse back to exactly those changes. Zero changes give the empty string.
use vstd::prelude::*;
use crate::hash::*;
use crate::conform::*;

verus! {
broadcast use {group_hash, group_hlt};

// ---- bytes
// the changes that `load_changes` parses out of a byte string
pub uninterp spec fn bytes_set(b: Seq<u8>) -> ISet<int>;
// the byte string is a sequence of valid chunks and nothing else
pub uninterp spec fn whole(b: Seq<u8>) -> bool;
// raw bytes of the changes, one after another
pub open spec fn raws(cs: Seq<Change>) -> Seq<u8> decreases cs.len() {
    if cs.len() == 0 { Seq::empty() } else { raws(cs.drop_last()) + cs.last().bytes@ }
}
// TRUSTED [B1]
#[verifier::external_body]
pub proof fn axiom_bytes(cs: Seq<Change>) requires chgs_ok(cs), ensures bytes_set(raws(cs)) == chgs_set(cs), whole(raws(cs)), { }

pub proof fn lemma_bytes_empty() ensures bytes_set(Seq::<u8>::empty()) == ISet::<int>::empty(), whole(Seq::<u8>::empty()) {
    let e = Seq::<Change>::empty();
    axiom_bytes(e); assert(raws(e) =~= Seq::<u8>::empty()); assert(chgs_set(e) =~= ISet::<int>::empty());
}
// some change gives at least one byte
pub proof fn lemma_raws_nonempty(cs: Seq<Change>) requires chgs_ok(cs), cs.len() > 0, ensures raws(cs).len() > 0, {
    axiom_bytes(cs); lemma_bytes_empty();
    assert(chgs_set(cs).contains(rank(chash(cs[0]))));
    if raws(cs).len() == 0 { assert(raws(cs) =~= Seq::<u8>::empty()); }
}

// ---- ChunkList
// CHANGE [B2]: derive attributes dropped.
pub struct ChunkList(pub Vec<Vec<u8>>);
pub open spec fn flat(v: Seq<Vec<u8>>) -> Seq<u8> decreases v.len() {
    if v.len() == 0 { Seq::empty() } else { flat(v.drop_last()) + v.last()@ }
}
// the changes in a chunk list: those parsed from the joined chunks (what the receiver does)
pub open spec fn chunk_set(c: ChunkList) -> ISet<int> { bytes_set(flat(c.0@)) }
// A list with chunks carries at least one change. This is not always so: `is_empty` tests for "no chunks", and
// saving a document without changes gives one chunk with no change in it. See `msg_chunks_ok`.
pub open spec fn chunks_ok(c: ChunkList) -> bool { c.0@.len() > 0 ==> chunk_set(c) != ISet::<int>::empty() }
// The chunks are valid, and if a message has chunks but no change in them, then its `heads` are empty. Proved for every message our code builds
// (out_wf in generate_sync_message); ASSUMED of a received one, as part of msg_wf.
pub open spec fn msg_chunks_ok(m: Message) -> bool { whole(flat(m.changes.0@)) && (chunks_ok(m.changes) || m.heads@.len() == 0) }

impl ChunkList {
    // CHANGE [B3]: `From<Vec<Vec<u8>>>::from` as an inherent function.
    pub fn from(v: Vec<Vec<u8>>) -> (r: ChunkList)
        ensures r.0 == v,
    {
        Self(v)
    }
    pub fn empty() -> (r: ChunkList)
        ensures chunk_set(r) == ISet::<int>::empty(), chunks_ok(r), whole(flat(r.0@)),
    {
        proof { lemma_bytes_empty(); }
        Self(Vec::new())
    }
    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self.0@.len() == 0), r ==> chunk_set(*self) == ISet::<int>::empty(),
    {
        proof { if self.0@.len() == 0 { lemma_bytes_empty(); assert(flat(self.0@) =~= Seq::<u8>::empty()); } }
        self.0.is_empty()
    }
    pub(crate) fn join(&self) -> (r: Vec<u8>)
        ensures r@ == flat(self.0@), bytes_set(r@) == chunk_set(*self),
    {
        // CHANGE [B4]: the capacity hint (sum of the lengths) is dropped.
        let mut result = Vec::new();

        // CHANGE [B5]: `for v in &self.0` -> while loop; `extend(v)` -> `extend_from_slice`.
        let mut i = 0;
        while i < self.0.len()
            invariant 0 <= i <= self.0.len(), result@ == flat(self.0@.take(i as int)),
            decreases self.0.len() - i,
        {
            let v = &self.0[i];
            proof { assert(self.0@.take(i as int + 1).drop_last() =~= self.0@.take(i as int)); }
            result.extend_from_slice(v.as_slice());
            i += 1;
        }
        assert(self.0@.take(i as int) =~= self.0@);

        result
    }
}

// ---- MessageBuilder
// CHANGE [B6]: `hashes: Cow<'a, [ChangeHash]>` is a Vec; so no lifetime parameter.
pub struct MessageBuilder {
    pub heads: Vec<ChangeHash>,
    pub need: Vec<ChangeHash>,
    pub have: Vec<Have>,
    pub changes: Vec<Vec<u8>>,
    pub hashes: Vec<ChangeHash>,
    pub flags: Option<MessageFlags>,
    pub version: MessageVersion,
}
pub open spec fn mb_hashes(b: MessageBuilder) -> Seq<ChangeHash> { b.hashes@ }
pub open spec fn mb_cset(b: MessageBuilder) -> ISet<int> { chunk_set(ChunkList(b.changes)) }   // the encoded changes
// a new builder: `s` are the noted hashes and `t` the encoded changes; nothing else is set. They differ only for a
// saved document, which also has the queued changes.
pub open spec fn mb_new(b: MessageBuilder, s: ISet<int>, t: ISet<int>) -> bool {
    vset(b.hashes@) == s && mb_cset(b) == t && whole(flat(b.changes@))
    && b.heads@.len() == 0 && b.need@.len() == 0 && b.have@.len() == 0 && b.flags is None
}

// CHANGE [B7]: `changes.iter().map(|c| c.hash()).collect()` as a loop.
fn collect_hashes(changes: &Vec<Change>) -> (r: Vec<ChangeHash>) ensures vset(r@) == chgs_set(changes@), {
    let mut r: Vec<ChangeHash> = Vec::new();
    let mut i = 0;
    while i < changes.len()
        invariant 0 <= i <= changes.len(), r@.len() == i, forall|k: int| 0 <= k < i ==> #[trigger] r@[k] == chash(changes@[k]),
        decreases changes.len() - i,
    { r.push(changes[i].hash()); i += 1; }
    proof {
        assert forall|x: int| chgs_set(changes@).contains(x) implies vset(r@).contains(x) by {
            let k = choose|k: int| 0 <= k < changes@.len() && rank(chash(#[trigger] changes@[k])) == x;
            assert(rank(r@[k]) == x);
        }
        assert forall|x: int| vset(r@).contains(x) implies chgs_set(changes@).contains(x) by {
            let k = choose|k: int| 0 <= k < r@.len() && rank(#[trigger] r@[k]) == x;
            assert(rank(chash(changes@[k])) == x);
        }
        assert(vset(r@) =~= chgs_set(changes@));
    }
    r
}

impl MessageBuilder {
    pub fn new(changes: Vec<Change>, sync_state: &State) -> (r: MessageBuilder)
        requires chgs_ok(changes@),
        ensures mb_new(r, chgs_set(changes@), chgs_set(changes@)), chunks_ok(ChunkList(r.changes)),
    {
        if sync_state.supports_v2_messages() {
            MessageBuilder::new_v2_from_changes(changes)
        } else {
            MessageBuilder::new_v1(changes)
        }
    }

    fn new_v1(changes: Vec<Change>) -> (r: MessageBuilder)
        requires chgs_ok(changes@),
        ensures mb_new(r, chgs_set(changes@), chgs_set(changes@)), chunks_ok(ChunkList(r.changes)),
    {
        let hashes = collect_hashes(&changes);
        let ghost cs = changes@;
        // CHANGE [B8]: the iterator chain that copies the raw bytes of each change is a loop.
        let changes = {
            let mut out: Vec<Vec<u8>> = Vec::new();
            let mut i = 0;
            while i < changes.len()
                invariant 0 <= i <= changes.len(), cs == changes@, out@.len() == i, flat(out@) == raws(cs.take(i as int)),
                decreases changes.len() - i,
            {
                let c = &changes[i];
                let ghost before = out@;
                let mut b: Vec<u8> = Vec::new();
                b.extend_from_slice(c.raw_bytes());
                out.push(b);
                proof {
                    assert(cs.take(i as int + 1).drop_last() =~= cs.take(i as int));
                    assert(out@.drop_last() =~= before);
                    assert(b@ =~= c.bytes@);
                }
                i += 1;
            }
            out
        };
        proof {
            assert(cs.take(cs.len() as int) =~= cs);
            axiom_bytes(cs);
            if cs.len() > 0 { assert(chgs_set(cs).contains(rank(chash(cs[0])))); }
        }
        MessageBuilder {
            heads: Vec::new(),
            need: Vec::new(),
            have: Vec::new(),
            changes,
            hashes,
            flags: None,
            version: MessageVersion::V1,
        }
    }

    fn new_empty_v2() -> (r: MessageBuilder)
        ensures mb_new(r, ISet::<int>::empty(), ISet::<int>::empty()), r.changes@.len() == 0,
    {
        proof { lemma_bytes_empty(); assert(vset(Seq::<ChangeHash>::empty()) =~= ISet::<int>::empty()); }
        MessageBuilder {
            heads: Vec::new(),
            need: Vec::new(),
            hashes: Vec::new(),
            changes: Vec::new(),
            have: Vec::new(),
            flags: None,
            version: MessageVersion::V2,
        }
    }

    fn new_v2_from_changes(changes: Vec<Change>) -> (r: MessageBuilder)
        requires chgs_ok(changes@),
        ensures mb_new(r, chgs_set(changes@), chgs_set(changes@)), chunks_ok(ChunkList(r.changes)),
    {
        let hashes = collect_hashes(&changes);
        // CHANGE [B4]: the capacity hint (sum of the lengths) is dropped.
        let mut encoded: Vec<u8> = Vec::new();
        // CHANGE [B5]: `for c in changes` -> while loop.
        let mut i = 0;
        while i < changes.len()
            invariant 0 <= i <= changes.len(), encoded@ == raws(changes@.take(i as int)),
            decreases changes.len() - i,
        {
            let c = &changes[i];
            proof { assert(changes@.take(i as int + 1).drop_last() =~= changes@.take(i as int)); }
            encoded.extend_from_slice(c.raw_bytes());
            i += 1;
        }
        proof {
            assert(changes@.take(i as int) =~= changes@); axiom_bytes(changes@);
            if changes@.len() > 0 { assert(chgs_set(changes@).contains(rank(chash(changes@[0])))); }
            else { assert(raws(changes@) =~= Seq::<u8>::empty()); }
        }
        Self::new_v2(encoded, hashes)
    }

    // Every hash must be of a change in `data`: with empty `data` the hashes are dropped.
    pub fn new_v2(data: Vec<u8>, hashes: Vec<ChangeHash>) -> (r: MessageBuilder)
        requires vset(hashes@).subset_of(bytes_set(data@)), whole(data@),
        ensures mb_new(r, vset(hashes@), bytes_set(data@)), data@.len() == 0 ==> r.changes@.len() == 0,
    {
        if data.is_empty() {
            proof { lemma_bytes_empty(); assert(data@ =~= Seq::<u8>::empty()); assert(vset(hashes@) =~= ISet::<int>::empty()); }
            return Self::new_empty_v2();
        }
        let r = MessageBuilder {
            heads: Vec::new(),
            need: Vec::new(),
            hashes,
            changes: vec![data],
            have: Vec::new(),
            flags: None,
            version: MessageVersion::V2,
        };
        proof { let s = r.changes@; assert(s.drop_last() =~= Seq::<Vec<u8>>::empty()); reveal_with_fuel(flat, 2); assert(flat(s) =~= data@); }
        r
    }

    pub fn is_empty(&self) -> (r: bool)
        ensures r == (mb_hashes(*self).len() == 0),
    {
        self.hashes.is_empty()
    }

    // CHANGE [C6]: returns &Vec<ChangeHash> instead of an iterator.
    pub fn hashes(&self) -> (r: &Vec<ChangeHash>)
        ensures r@ == mb_hashes(*self),
    {
        &self.hashes
    }

    pub fn heads(mut self, heads: Vec<ChangeHash>) -> (r: Self)
        ensures r == (MessageBuilder { heads: heads, ..self }),
    {
        self.heads = heads;
        self
    }

    pub fn need(mut self, need: Vec<ChangeHash>) -> (r: Self)
        ensures r == (MessageBuilder { need: need, ..self }),
    {
        self.need = need;
        self
    }

    pub fn have(mut self, have: Vec<Have>) -> (r: Self)
        ensures r == (MessageBuilder { have: have, ..self }),
    {
        self.have = have;
        self
    }

    pub fn flags(mut self, flags: Option<MessageFlags>) -> (r: Self)
        ensures r == (MessageBuilder { flags: flags, ..self }),
    {
        self.flags = flags;
        self
    }

    pub fn build(self) -> (r: Message)
        ensures r == (Message { heads: self.heads, need: self.need, have: self.have, changes: ChunkList(self.changes), flags: self.flags, version: self.version }),
    {
        Message {
            heads: self.heads,
            need: self.need,
            have: self.have,
            changes: ChunkList::from(self.changes),
            flags: self.flags,
            version: self.version,
        }
    }
}
} // verus!
