// The queue of changes that wait for their dependencies (staging.rs), copied.
use vstd::prelude::*;
use std::collections::HashSet;
use crate::hash::*;
use crate::conform::*;

verus! {
broadcast use {vstd::std_specs::hash::group_hash_axioms, group_hash, axiom_hash_key};

// CHANGE [Q1]: `incoming_actor_seqs` is dropped; it is read only by a debug assertion and the duplicate test of ChangeBatch.
pub struct StagedChanges {
    pub changes: Vec<Change>,
    /// Hash membership for staged changes.
    pub hashes: HashSet<ChangeHash>,
}
pub open spec fn has_hash(v: Seq<Change>, h: ChangeHash) -> bool { exists|i: int| 0 <= i < v.len() && chash(#[trigger] v[i]) == h }
pub open spec fn distinct(v: Seq<Change>) -> bool { forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && chash(#[trigger] v[i]) == chash(#[trigger] v[j]) ==> i == j }
// valid changes, each once, and `hashes` holds their hashes
pub open spec fn staged_ok(s: StagedChanges) -> bool {
    chgs_ok(s.changes@) && distinct(s.changes@) && forall|h: ChangeHash| #[trigger] s.hashes@.contains(h) <==> has_hash(s.changes@, h)
}
} // verus!
