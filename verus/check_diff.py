#!/usr/bin/env python3
"""Diff every function copied into conform.rs against the original source.

usage: check_diff.py            compare against expected_diff.txt (exit 1 on any difference)
       check_diff.py --update   rewrite expected_diff.txt
       check_diff.py --show     print the diff

Original = rust/automerge/src at the current checkout (includes the committed on_timeout patch).
Function text is cut by brace matching from the line matching `fn NAME(` after an optional anchor.
Blank lines and leading/trailing whitespace are ignored.
"""
import difflib, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "rust", "automerge", "src")
VF = {}
def vsrc(name):
    if name not in VF: VF[name] = open(os.path.join(HERE, name)).read()
    return VF[name]

# (label, original file, original anchor, original fn, verus anchor, verus fn)
ITEMS = [
    ("SyncDoc::generate_sync_message", "sync.rs", r"impl SyncDoc for Automerge", "generate_sync_message", r"impl Automerge", "generate_sync_message"),
    ("SyncDoc::receive_sync_message", "sync.rs", r"impl SyncDoc for Automerge", "receive_sync_message", r"receive_sync_message \(copied\)", "receive_sync_message"),
    ("Automerge::receive_sync_message_inner", "sync.rs", r"impl Automerge \{", "receive_sync_message_inner", r"receive_sync_message \(copied\)", "receive_sync_message_inner"),
    ("Automerge::make_bloom_filter", "sync.rs", r"impl Automerge \{", "make_bloom_filter", r"impl Automerge", "make_bloom_filter"),
    ("Message::reset", "sync.rs", r"impl Message \{", "reset", r"impl Message \{", "reset"),
    ("MessageFlags::new", "sync.rs", r"impl MessageFlags", "new", r"pub struct MessageFlags", "new"),
    ("MessageFlags::contains", "sync.rs", r"impl MessageFlags", "contains", r"pub struct MessageFlags", "contains"),
    ("MessageFlags::set", "sync.rs", r"impl MessageFlags", "set", r"pub struct MessageFlags", "set"),
    ("State::on_timeout", "sync/state.rs", r"impl State", "on_timeout", r"impl State", "on_timeout"),
    ("State::supports_v2_messages", "sync/state.rs", r"impl State", "supports_v2_messages", r"impl State", "supports_v2_messages"),
    ("State::peer_supports_sync_reset", "sync/state.rs", r"impl State", "peer_supports_sync_reset", r"impl State", "peer_supports_sync_reset"),
    ("State::is_peer_read_only", "sync/state.rs", r"impl State", "is_peer_read_only", r"impl State", "is_peer_read_only"),
    ("State::send_doc", "sync/state.rs", r"impl State", "send_doc", r"impl State", "send_doc"),
    ("State::their", "sync/state.rs", r"impl State", "their", r"impl State", "their"),
    # (label, original file, original anchor, original fn, verus anchor, verus fn, verus file)
    ("BloomFilter::get_probes", "sync/bloom.rs", r"impl BloomFilter \{", "get_probes", r"impl BloomFilter", "get_probes", "bloom.rs"),
    ("BloomFilter::add_hash", "sync/bloom.rs", r"impl BloomFilter \{", "add_hash", r"impl BloomFilter", "add_hash", "bloom.rs"),
    ("BloomFilter::set_bit", "sync/bloom.rs", r"impl BloomFilter \{", "set_bit", r"impl BloomFilter", "set_bit", "bloom.rs"),
    ("BloomFilter::get_bit", "sync/bloom.rs", r"impl BloomFilter \{", "get_bit", r"impl BloomFilter", "get_bit", "bloom.rs"),
    ("BloomFilter::contains_hash", "sync/bloom.rs", r"impl BloomFilter \{", "contains_hash", r"impl BloomFilter", "contains_hash", "bloom.rs"),
    ("Automerge::get_hashes_to_send", "sync.rs", r"impl Automerge \{", "get_hashes_to_send", r"impl Automerge", "get_hashes_to_send", "hts.rs"),
    ("BloomFilter::from_hashes", "sync/bloom.rs", r"impl BloomFilter \{", "from_hashes", r"impl BloomFilter", "from_hashes", "bloom.rs"),
    ("ChunkList::empty", "sync.rs", r"impl ChunkList \{", "empty", r"impl ChunkList", "empty", "builder.rs"),
    ("ChunkList::is_empty", "sync.rs", r"impl ChunkList \{", "is_empty", r"impl ChunkList", "is_empty", "builder.rs"),
    ("ChunkList::join", "sync.rs", r"impl ChunkList \{", "join", r"impl ChunkList", "join", "builder.rs"),
    ("MessageBuilder::new", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "new", r"impl MessageBuilder", "new", "builder.rs"),
    ("MessageBuilder::new_v1", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "new_v1", r"impl MessageBuilder", "new_v1", "builder.rs"),
    ("MessageBuilder::new_empty_v2", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "new_empty_v2", r"impl MessageBuilder", "new_empty_v2", "builder.rs"),
    ("MessageBuilder::new_v2_from_changes", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "new_v2_from_changes", r"impl MessageBuilder", "new_v2_from_changes", "builder.rs"),
    ("MessageBuilder::new_v2", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "new_v2", r"impl MessageBuilder", "new_v2", "builder.rs"),
    ("MessageBuilder::is_empty", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "is_empty", r"impl MessageBuilder", "is_empty", "builder.rs"),
    ("MessageBuilder::hashes", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "hashes", r"impl MessageBuilder", "hashes", "builder.rs"),
    ("MessageBuilder::heads", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "heads", r"impl MessageBuilder", "heads", "builder.rs"),
    ("MessageBuilder::need", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "need", r"impl MessageBuilder", "need", "builder.rs"),
    ("MessageBuilder::have", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "have", r"impl MessageBuilder", "have", "builder.rs"),
    ("MessageBuilder::flags", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "flags", r"impl MessageBuilder", "flags", "builder.rs"),
    ("MessageBuilder::build", "sync/message_builder.rs", r"impl<'a> MessageBuilder<'a>", "build", r"impl MessageBuilder", "build", "builder.rs"),
    ("ChangeGraph::new", "change_graph.rs", r"impl ChangeGraph \{", "new", r"impl ChangeGraph \{", "new", "graph.rs"),
    ("ChangeGraph::len", "change_graph.rs", r"impl ChangeGraph \{", "len", r"impl ChangeGraph \{", "len", "graph.rs"),
    ("ChangeGraph::has_change", "change_graph.rs", r"impl ChangeGraph \{", "has_change", r"impl ChangeGraph \{", "has_change", "graph.rs"),
    ("ChangeGraph::get_build_indexes", "change_graph.rs", r"impl ChangeGraph \{", "get_build_indexes", r"impl ChangeGraph \{", "get_build_indexes", "graph.rs"),
    ("ChangeGraph::get_hashes", "change_graph.rs", r"impl ChangeGraph \{", "get_hashes", r"impl ChangeGraph \{", "get_hashes", "graph.rs"),
    ("ChangeGraph::update_heads", "change_graph.rs", r"impl ChangeGraph \{", "update_heads", r"impl ChangeGraph \{", "update_heads", "graph.rs"),
    ("ChangeGraph::add_nodes", "change_graph.rs", r"impl ChangeGraph \{", "add_nodes", r"impl ChangeGraph \{", "add_nodes", "graph.rs"),
    ("ChangeGraph::add_change", "change_graph.rs", r"impl ChangeGraph \{", "add_change", r"impl ChangeGraph \{", "add_change", "graph.rs"),
    ("ChangeGraph::cache_clock", "change_graph.rs", r"impl ChangeGraph \{", "cache_clock", r"impl ChangeGraph \{", "cache_clock", "graph.rs"),
    ("ChangeGraph::add_parent", "change_graph.rs", r"impl ChangeGraph \{", "add_parent", r"impl ChangeGraph \{", "add_parent", "graph.rs"),
    ("ChangeGraph::deps", "change_graph.rs", r"impl ChangeGraph \{", "deps", r"impl ChangeGraph \{", "deps", "graph.rs"),
    ("ChangeGraph::parents", "change_graph.rs", r"impl ChangeGraph \{", "parents", r"impl ChangeGraph \{", "parents", "graph.rs"),
    ("ChangeGraph::heads_to_nodes", "change_graph.rs", r"impl ChangeGraph \{", "heads_to_nodes", r"impl ChangeGraph \{", "heads_to_nodes", "graph.rs"),
    ("ChangeGraph::seq_clock_for_heads", "change_graph.rs", r"impl ChangeGraph \{", "seq_clock_for_heads", r"impl ChangeGraph \{", "seq_clock_for_heads", "graph.rs"),
    ("ChangeGraph::clock_data_for", "change_graph.rs", r"impl ChangeGraph \{", "clock_data_for", r"impl ChangeGraph \{", "clock_data_for", "graph.rs"),
    ("ChangeGraph::calculate_clock", "change_graph.rs", r"impl ChangeGraph \{", "calculate_clock", r"impl ChangeGraph \{", "calculate_clock", "graph.rs"),
    ("ChangeGraph::calculate_clock_inner", "change_graph.rs", r"impl ChangeGraph \{", "calculate_clock_inner", r"impl ChangeGraph \{", "calculate_clock_inner", "graph.rs"),
    ("ChangeGraph::remove_ancestors", "change_graph.rs", r"impl ChangeGraph \{", "remove_ancestors", r"impl ChangeGraph \{", "remove_ancestors", "graph.rs"),
    ("SeqClock::get_for_actor", "clock.rs", r"impl SeqClock \{", "get_for_actor", r"impl SeqClock \{", "get_for_actor", "graph.rs"),
    ("SeqClock::empty_like", "clock.rs", r"impl SeqClock \{", "empty_like", r"impl SeqClock \{", "empty_like", "graph.rs"),
    ("SeqClock::include", "clock.rs", r"impl SeqClock \{", "include", r"impl SeqClock \{", "include", "graph.rs"),
    ("SeqClock::merge", "clock.rs", r"impl SeqClock \{", "merge", r"impl SeqClock \{", "merge", "graph.rs"),
    ("Automerge::get_heads", "automerge.rs", r"impl Automerge \{", "get_heads", r"impl Automerge \{", "get_heads", "doc.rs"),
    ("Automerge::has_change", "automerge.rs", r"impl Automerge \{", "has_change", r"impl Automerge \{", "has_change", "doc.rs"),
    ("Automerge::missing_deps_from", "automerge.rs", r"impl Automerge \{", "missing_deps_from", r"impl Automerge \{", "missing_deps_from", "doc.rs"),
    ("Automerge::filter_changes", "automerge.rs", r"impl Automerge \{", "filter_changes", r"impl Automerge \{", "filter_changes", "doc.rs"),
    ("ChangeGraph::seq_for_actor", "change_graph.rs", r"impl ChangeGraph \{", "seq_for_actor", r"impl ChangeGraph \{", "seq_for_actor", "graph.rs"),
    ("ChangeGraph::is_empty", "change_graph.rs", r"impl ChangeGraph \{", "is_empty", r"impl ChangeGraph \{", "is_empty", "graph.rs"),
    ("ChangeGraph::insert_actor", "change_graph.rs", r"impl ChangeGraph \{", "insert_actor", r"impl ChangeGraph \{", "insert_actor", "graph.rs"),
    ("SeqClock::shift_actor", "clock.rs", r"impl SeqClock \{", "shift_actor", r"impl SeqClock \{", "shift_actor", "graph.rs"),
    ("ChangeBatch::new", "staging.rs", r"impl ChangeBatch \{", "new", r"impl ChangeBatch \{", "new", "staging.rs"),
    ("ChangeBatch::push", "staging.rs", r"impl ChangeBatch \{", "push", r"impl ChangeBatch \{", "push", "staging.rs"),
    ("StagedChanges::prepare", "staging.rs", r"impl StagedChanges \{", "prepare", r"impl StagedChanges \{", "prepare", "staging.rs"),
    ("StagedChanges::is_empty", "staging.rs", r"impl StagedChanges \{", "is_empty", r"impl StagedChanges \{", "is_empty", "staging.rs"),
    ("StagedChanges::remove_actor_branch_from", "staging.rs", r"impl StagedChanges \{", "remove_actor_branch_from", r"impl StagedChanges \{", "remove_actor_branch_from", "staging.rs"),
    ("StagedChanges::extend", "staging.rs", r"impl StagedChanges \{", "extend", r"impl StagedChanges \{", "extend", "staging.rs"),
    ("StagedChanges::remove_completed", "staging.rs", r"impl StagedChanges \{", "remove_completed", r"impl StagedChanges \{", "remove_completed", "staging.rs"),
    ("PreparedChanges::changes", "staging.rs", r"impl<'staged> PreparedChanges", "changes", r"impl PreparedChanges", "changes", "staging.rs"),
    ("Preparation::new", "staging.rs", r"impl<'staged> Preparation<", "new", r"impl<'staged> Preparation<", "new", "staging.rs"),
    ("Preparation::step", "staging.rs", r"impl<'staged> Preparation<", "step", r"impl<'staged> Preparation<", "step", "staging.rs"),
    ("Preparation::run", "staging.rs", r"impl<'staged> Preparation<", "run", r"impl<'staged> Preparation<", "run", "staging.rs"),
    ("Preparation::finish", "staging.rs", r"impl<'staged> Preparation<", "finish", r"impl<'staged> Preparation<", "finish", "staging.rs"),
    ("ActorTable::lookup", "actor/table.rs", r"impl ActorTable \{", "lookup", r"impl ActorTable \{", "lookup", "apply.rs"),
    ("ActorTable::insert", "actor/table.rs", r"impl ActorTable \{", "insert", r"impl ActorTable \{", "insert", "apply.rs"),
    ("ActorMaintenance::insert", "automerge/actor.rs", r"impl<'a> ActorMaintenance<'a>", "insert", r"enum ActorInsert", "insert_actor", "apply.rs"),
    ("History::update", "automerge/history.rs", r"impl<'a> History<'a>", "update", r"impl<'a> History<'a>", "update", "apply.rs"),
    ("History::update_heads", "automerge/history.rs", r"impl<'a> History<'a>", "update_heads", r"impl<'a> History<'a>", "update_heads", "apply.rs"),
    ("Automerge::is_empty", "automerge.rs", r"impl Automerge \{", "is_empty", r"impl Automerge \{", "is_empty", "apply.rs"),
    ("Automerge::seq_for_actor", "automerge.rs", r"impl Automerge \{", "seq_for_actor", r"impl Automerge \{", "seq_for_actor", "apply.rs"),
    ("Automerge::has_actor_seq", "automerge.rs", r"impl Automerge \{", "has_actor_seq", r"impl Automerge \{", "has_actor_seq", "apply.rs"),
    ("Automerge::apply_changes_log_patches", "automerge.rs", r"impl Automerge \{", "apply_changes_log_patches", r"impl Automerge \{", "apply_changes_log_patches", "apply.rs"),
    ("Automerge::apply_changes_batch_log_patches", "automerge/apply.rs", r"impl Automerge \{", "apply_changes_batch_log_patches", r"impl Automerge \{", "apply_changes_batch_log_patches", "apply.rs"),
    ("Automerge::apply_ready", "automerge/apply.rs", r"impl Automerge \{", "apply_ready", r"impl Automerge \{", "apply_ready", "apply.rs"),
    ("Automerge::load_incremental_log_patches", "automerge.rs", r"impl Automerge \{", "load_incremental_log_patches", r"impl Automerge \{", "load_incremental_log_patches", "apply.rs"),
]

def cut(text, anchor, fn):
    m = re.search(anchor, text)
    if not m:
        sys.exit("anchor not found: " + anchor)
    m2 = re.compile(r"^[ \t]*(?:pub(?:\([a-z]+\))? )?fn " + re.escape(fn) + r"(?=[(<])", re.M).search(text, m.start())
    if not m2:
        sys.exit("fn not found: " + fn)
    start = text.rfind("\n", 0, m2.start()) + 1
    i = text.index("{", m2.end())
    own = re.compile(r"\n[ \t]*\{[ \t]*\n").search(text, m2.end())
    if own and re.search(r"\b(requires|ensures)\b", text[m2.end():own.end()]) and own.start() < text.find("\n    pub fn ", m2.end()) if text.find("\n    pub fn ", m2.end()) > 0 else own and re.search(r"\b(requires|ensures)\b", text[m2.end():own.end()]):
        i = own.end() - 2 - (len(own.group(0)) - len(own.group(0).lstrip()) if False else 0)
        i = text.index("{", own.start())
    # skip a `{` that is inside the signature's where/ensures: take first `{` at depth 0 after the `)`/`->`
    # (copied functions have no braces in signatures except spec blocks; those are handled by the verus side skipping below)
    depth, j = 0, i
    while True:
        c = text[j]
        if c == "{": depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0: break
        j += 1
    return text[start:j + 1]

def norm(s):
    return [l.strip() for l in s.splitlines() if l.strip()]

out = []
for item in ITEMS:
    label, of, oa, ofn, va, vfn = item[:6]
    vfile = item[6] if len(item) > 6 else "conform.rs"
    o = cut(open(os.path.join(SRC, of)).read(), oa, ofn)
    v = cut(vsrc(vfile), va, vfn)
    d = list(difflib.unified_diff(norm(o), norm(v), "original " + of + " " + ofn, "verus/" + vfile + " " + vfn, lineterm="", n=0))
    out.append("=== " + label)
    out.extend(d if d else ["(identical)"])
text = "\n".join(out) + "\n"
exp = os.path.join(HERE, "expected_diff.txt")
if "--update" in sys.argv:
    open(exp, "w").write(text); print("updated", exp)
elif "--show" in sys.argv:
    print(text)
else:
    if open(exp).read() == text: print("diff matches expected_diff.txt"); sys.exit(0)
    sys.stdout.writelines(difflib.unified_diff(open(exp).read().splitlines(True), text.splitlines(True), "expected", "actual"))
    sys.exit(1)
