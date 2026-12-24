// Runs of the copied sync code (conform.rs) and the theorems about them: safety and liveness.
use vstd::prelude::*;
use crate::model as M;
use crate::hash::*;
use crate::conform::*;
use crate::builder::*;

verus! {

// =====================================================================================
// Part D: composition. A run of the real code (two Automerge documents, two sync States, a ghost network of
// abstract messages) is a run of the model, so the model's theorems apply to it.
// What is assumed (not proved): `step_edit` (a local edit conforms to the model's Edit step: no code for it here),
// that every delivered message satisfies msg_wf, that receive returns Ok, and that read-only mode is off and no reset is
// pending. The size bounds a_small and a_fits and the condition a_readable are assumed anew at every step where they are
// needed; that a run keeps them is not proved.
// =====================================================================================
pub struct Cfg { pub a: Seq<Automerge>, pub s: Seq<State>, pub net: Seq<ISet<M::Msg>> }

pub open spec fn abs_cfg(c: Cfg) -> M::World {
    M::World { peers: Seq::new(2, |i: int| abs_peer(c.a[i], c.s[i])), net: c.net }
}
pub open spec fn cfg_peer_ok(c: Cfg, i: int) -> bool {
    a_wf(c.a[i]) && st_wf(c.s[i], c.a[i]) && !c.s[i].read_only && !c.s[i].peer_read_only && !c.s[i].needs_reset
    && a_deps(c.a[i]) == a_deps(c.a[0]) && a_n(c.a[i]) == a_n(c.a[0])
}
pub open spec fn cfg_wf(c: Cfg) -> bool {
    c.a.len() == 2 && c.s.len() == 2 && c.net.len() == 2 && cfg_peer_ok(c, 0) && cfg_peer_ok(c, 1)
}
pub open spec fn cfg_d(c: Cfg) -> M::Deps { a_deps(c.a[0]) }
pub open spec fn cfg_n(c: Cfg) -> int { a_n(c.a[0]) }

pub open spec fn gen_rel(c: Cfg, c2: Cfg, who: int, s1: State, r: Option<Message>) -> bool {
    // a_small is a hypothesis of generate_sync_message: below 0x0CCC_CCCC changes (not checked by the real code). That every
    // change depends on its actor's previous one is part of cfg_wf (conform.rs, a_wf)
    // a_readable: another party can read the saved document (conform.rs), also a hypothesis at every step.
    a_small(c.a[who]) && a_readable(c.a[who]) && gen_post(c.a[who], c.s[who], s1, r)
    && c2.a == c.a && c2.s == c.s.update(who, s1)
    && c2.net == (match r { Some(m) => c.net.update(who, c.net[who].insert(abs_msg(m))), None => c.net })
}
pub open spec fn step_gen(c: Cfg, c2: Cfg, who: int) -> bool { exists|s1: State, r: Option<Message>| gen_rel(c, c2, who, s1, r) }
pub open spec fn recv_core(c: Cfg, c2: Cfg, who: int, keep: bool, msg: Message, a1: Automerge, s1: State) -> bool {
    // a_fits is a hypothesis of receive_sync_message: 32-bit numbering suffices (not checked by the real code)
    c.net[1 - who].contains(abs_msg(msg)) && a_fits(c.a[who], msg) && !msg_sr(msg)
    && recv_post(c.a[who], c.s[who], msg, a1, s1, Result::<(), AutomergeError>::Ok(()))
    && c2.a == c.a.update(who, a1) && c2.s == c.s.update(who, s1)
    && c2.net == (if keep { c.net } else { c.net.update(1 - who, c.net[1 - who].remove(abs_msg(msg))) })
}
// `msg_wf` is the precondition of receive_sync_message; here it is a hypothesis of the step (proved for generated
// messages in lemma_gen_model, used by Part E).
pub open spec fn recv_rel(c: Cfg, c2: Cfg, who: int, keep: bool, msg: Message, a1: Automerge, s1: State) -> bool {
    msg_wf(msg, c.a[who]) && recv_core(c, c2, who, keep, msg, a1, s1)
}
pub open spec fn step_recv(c: Cfg, c2: Cfg, who: int, keep: bool) -> bool {
    exists|msg: Message, a1: Automerge, s1: State| recv_rel(c, c2, who, keep, msg, a1, s1)
}
pub open spec fn tmo_rel(c: Cfg, c2: Cfg, who: int, s1: State) -> bool {
    abs_state(s1) == M::tmo(abs_state(c.s[who]))
    && s1.read_only == c.s[who].read_only && s1.peer_read_only == c.s[who].peer_read_only
    && (forall|a: Automerge| st_wf(s1, a) == st_wf(c.s[who], a))
    && c2.a == c.a && c2.s == c.s.update(who, s1) && c2.net == c.net
}
pub open spec fn step_tmo(c: Cfg, c2: Cfg, who: int) -> bool { exists|s1: State| tmo_rel(c, c2, who, s1) }
pub open spec fn drop_rel(c: Cfg, c2: Cfg, who: int, m: M::Msg) -> bool {
    c.net[who].contains(m) && c2.a == c.a && c2.s == c.s && c2.net == c.net.update(who, c.net[who].remove(m))
}
pub open spec fn step_drop(c: Cfg, c2: Cfg, who: int) -> bool { exists|m: M::Msg| drop_rel(c, c2, who, m) }
// TRUSTED: a local edit adds one change `ch` to the document, as the model's Edit step does (no code is verified here).
// If a queued change has the actor and number of the new one, the real code removes it, and what depends on it, from the
// queue. Such an edit is not described here: the queue stays the same.
pub open spec fn edit_rel(c: Cfg, c2: Cfg, who: int, a1: Automerge, ch: int) -> bool {
    M::guard(cfg_d(c), cfg_n(c), abs_cfg(c), M::Step::Edit { who, c: ch })
    && a_wf(a1) && a_deps(a1) == a_deps(c.a[who]) && a_n(a1) == a_n(c.a[who])
    && a_doc(a1) == a_doc(c.a[who]).insert(ch) && a_queue(a1) == a_queue(c.a[who])
    && c2.a == c.a.update(who, a1) && c2.s == c.s && c2.net == c.net
}
pub open spec fn step_edit(c: Cfg, c2: Cfg, who: int) -> bool { exists|a1: Automerge, ch: int| edit_rel(c, c2, who, a1, ch) }
pub open spec fn step_any(c: Cfg, c2: Cfg, who: int, keep: bool) -> bool {
    (who == 0 || who == 1) && (step_gen(c, c2, who) || step_recv(c, c2, who, keep) || step_tmo(c, c2, who)
        || step_drop(c, c2, who) || step_edit(c, c2, who))
}
pub open spec fn code_next(c: Cfg, c2: Cfg) -> bool { exists|who: int, keep: bool| step_any(c, c2, who, keep) }

// A code step is a model step (and keeps the code configuration well-formed).
pub proof fn lemma_code_step(c: Cfg, c2: Cfg)
    requires cfg_wf(c), code_next(c, c2),
    ensures cfg_wf(c2), exists|st: M::Step| M::next(cfg_d(c), cfg_n(c), abs_cfg(c), st, abs_cfg(c2)),
{
    let d = cfg_d(c); let n = cfg_n(c);
    let (who, keep0) = choose|who: int, keep: bool| step_any(c, c2, who, keep);
    let w = abs_cfg(c); let w2 = abs_cfg(c2);
    assert(w.peers.len() == 2);
    assert(cfg_peer_ok(c, who) && cfg_peer_ok(c, 1 - who));
    if step_gen(c, c2, who) {
        let (s1, r) = choose|s1: State, r: Option<Message>| gen_rel(c, c2, who, s1, r);
        let a = c.a[who]; let p = abs_peer(a, c.s[who]);
        assert(a_deps(a) == d && a_n(a) == n);
        let (bloom, send, pay) = choose|bloom: ISet<int>, send: ISet<int>, pay: ISet<int>| {
            &&& a_doc(a).difference(M::closure(a_deps(a), a_n(a), vset(c.s[who].shared_heads@))).subset_of(bloom)
            &&& send_ok(a, p, send, pay)
            &&& abs_peer(a, s1) == (#[trigger] M::gen_s(a_deps(a), a_n(a), p, bloom, fake_of(c.s[who]), send, pay)).0
            &&& gen_msg_ok(p, r, M::gen_s(a_deps(a), a_n(a), p, bloom, fake_of(c.s[who]), send, pay).1) };
        let fake = fake_of(c.s[who]);
        let ord = send == M::send_set(d, n, p) && pay == send;
        let st = if ord { M::Step::Gen { who, bloom, fake } } else { M::Step::GenDoc { who, bloom, fake } };
        assert(M::next(d, n, w, st, w2)) by {
            assert(p == w.peers[who]);
            if ord { assert(M::gen_s(d, n, p, bloom, fake, send, pay) == M::gen(d, n, p, bloom, fake)); }
            let g = M::gen_s(d, n, p, bloom, fake, send, pay);
            assert(w2.peers =~= w.peers.update(who, g.0));
            match r { Some(m) => { assert(g.1 == Some(abs_msg(m))); }, None => { assert(g.1 is None); } }
        }
        assert(cfg_wf(c2)) by { assert(c2.s.len() == 2 && c2.net.len() == 2); assert(cfg_peer_ok(c2, who)); assert(cfg_peer_ok(c2, 1 - who)); }
    } else if step_recv(c, c2, who, keep0) {
        let keep = keep0;
        let (msg, a1, s1) = choose|msg: Message, a1: Automerge, s1: State| recv_rel(c, c2, who, keep, msg, a1, s1);
        let p = abs_peer(c.a[who], c.s[who]); let m = abs_msg(msg); let s2 = a_doc(a1);
        let st = M::Step::Recv { who, m, s2, keep };
        assert(M::next(d, n, w, st, w2)) by {
            assert(a_deps(c.a[who]) == d && a_n(c.a[who]) == n);
            assert(w2.peers =~= w.peers.update(who, M::recv(d, n, p, m, s2)));
        }
        assert(cfg_wf(c2)) by {
            assert(a_deps(a1) == d && a_n(a1) == n);
            assert(c2.s.len() == 2 && c2.a.len() == 2 && c2.net.len() == 2);
            assert(cfg_peer_ok(c2, who)); assert(cfg_peer_ok(c2, 1 - who));
        }
    } else if step_tmo(c, c2, who) {
        let s1 = choose|s1: State| tmo_rel(c, c2, who, s1);
        let st = M::Step::Timeout { who };
        assert(M::next(d, n, w, st, w2)) by {
            assert(abs_peer(c.a[who], s1) == M::tmo(abs_peer(c.a[who], c.s[who])));
            assert(w2.peers =~= w.peers.update(who, M::tmo(w.peers[who])));
        }
        assert(cfg_wf(c2)) by { assert(cfg_peer_ok(c2, who)); assert(cfg_peer_ok(c2, 1 - who)); }
    } else if step_drop(c, c2, who) {
        let m = choose|m: M::Msg| drop_rel(c, c2, who, m);
        let st = M::Step::Drop { who, m };
        assert(M::next(d, n, w, st, w2)) by { assert(w2.peers =~= w.peers); }
        assert(cfg_wf(c2));
    } else {
        let (a1, ch) = choose|a1: Automerge, ch: int| edit_rel(c, c2, who, a1, ch);
        let st = M::Step::Edit { who, c: ch };
        assert(M::next(d, n, w, st, w2)) by {
            let p = w.peers[who];
            assert(w2.peers =~= w.peers.update(who, M::Peer { doc: p.doc.insert(ch), ..p }));
        }
        assert(cfg_wf(c2)) by {
            assert(cfg_peer_ok(c2, who)); assert(cfg_peer_ok(c2, 1 - who));
            assert(vset(c.s[who].shared_heads@).subset_of(a_doc(a1)));
        }
    }
}

// A run: cs(0), cs(1), ..., cs(k), each step a code step.
pub open spec fn code_run(cs: spec_fn(nat) -> Cfg, k: nat) -> bool {
    cfg_wf(cs(0)) && forall|i: nat| i < k ==> #[trigger] code_next(cs(i), cs(i + 1))
}
// The start of a session: nothing in flight and nothing known about the peer (so the model's `inv` holds by a_wf).
pub open spec fn session_start(c: Cfg) -> bool {
    cfg_wf(c) && c.net[0] == ISet::<M::Msg>::empty() && c.net[1] == ISet::<M::Msg>::empty()
    && c.s[0].their_heads is None && c.s[1].their_heads is None
}
pub proof fn lemma_session_inv(c: Cfg)
    requires session_start(c), ensures M::inv(cfg_d(c), cfg_n(c), abs_cfg(c)),
{
    let d = cfg_d(c); let n = cfg_n(c); let w = abs_cfg(c);
    assert(w.peers.len() == 2);
    assert forall|i: int| 0 <= i < 2 implies M::peer_inv(d, n, w, i) by {
        assert(cfg_peer_ok(c, i));
        assert(a_deps(c.a[i]) == d);
        assert(w.peers[i].their_heads is None);
    }
}
// by induction: every configuration of a run satisfies cfg_wf and the model's safety invariant
pub proof fn lemma_run_inv(cs: spec_fn(nat) -> Cfg, k: nat)
    requires code_run(cs, k), session_start(cs(0)),
    ensures cfg_wf(cs(k)), M::inv(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k))), cfg_d(cs(k)) == cfg_d(cs(0)), cfg_n(cs(k)) == cfg_n(cs(0)),
    decreases k,
{
    if k == 0 { lemma_session_inv(cs(0)); } else {
        lemma_run_inv(cs, (k - 1) as nat);
        let c = cs((k - 1) as nat); let c2 = cs(k);
        let i = (k - 1) as nat;
        assert(code_next(cs(i), cs(i + 1)));
        assert(i + 1 == k);
        lemma_code_step(c, c2);
        let st = choose|st: M::Step| M::next(cfg_d(c), cfg_n(c), abs_cfg(c), st, abs_cfg(c2));
        assert(M::wf(cfg_d(c), cfg_n(c)));
        M::lemma_step(cfg_d(c), cfg_n(c), abs_cfg(c), st, abs_cfg(c2));
        assert(cfg_d(c2) == cfg_d(c) && cfg_n(c2) == cfg_n(c)) by {
            assert(a_deps(c2.a[0]) == a_deps(c2.a[0]));
        }
    }
}
// SAFETY OF THE CODE: in any run of the code from a session start, if at the end both peers are in the state in which
// generate_sync_message answers None through its heads_equal branch (model: report_in_sync), the documents are equal.
pub proof fn theorem_code_safety(cs: spec_fn(nat) -> Cfg, k: nat)
    requires code_run(cs, k), session_start(cs(0)),
        M::report_in_sync(cfg_d(cs(k)), cfg_n(cs(k)), abs_peer(cs(k).a[0], cs(k).s[0])),
        M::report_in_sync(cfg_d(cs(k)), cfg_n(cs(k)), abs_peer(cs(k).a[1], cs(k).s[1])),
    ensures a_doc(cs(k).a[0]) == a_doc(cs(k).a[1]),
{
    lemma_run_inv(cs, k);
    let c = cs(k);
    assert(M::wf(cfg_d(c), cfg_n(c)));
    M::theorem_safety_inv(cfg_d(c), cfg_n(c), abs_cfg(c));
}

// =====================================================================================
// Part E (vlm47_amcode#3): LIVENESS OF THE CODE.  A code run is a sequence of code ROUNDS; a round is the model's
// lock-step round (Timeout A, Timeout B, generate A, generate B, deliver or drop A's message, deliver or drop
// B's message) made of calls to the copied functions.  Each generate call may be the ordinary Gen or the
// whole-document GenDoc (gen_post allows both), chosen by the code, not by us.  Every message that is delivered is
// the message the other peer generated, and `msg_wf` of it is PROVED (lemma_gen_model), not assumed.
// =====================================================================================
pub struct CRound { pub c1: Cfg, pub c2: Cfg, pub c3: Cfg, pub c4: Cfg, pub c5: Cfg,
    pub ra: Option<Message>, pub rb: Option<Message>, pub lossa: bool, pub lossb: bool }

// generate_sync_message returned `r` (its ensures include out_wf(r), as needs_reset is false: cfg_peer_ok)
pub open spec fn gen_rel_r(c: Cfg, c2: Cfg, who: int, r: Option<Message>) -> bool {
    (exists|s1: State| gen_rel(c, c2, who, s1, r)) && out_wf(r)
}
// the message `r` generated by peer `from` is dropped (loss) or received (not kept) by the other peer
pub open spec fn deliver(c: Cfg, c2: Cfg, from: int, r: Option<Message>, loss: bool) -> bool {
    match r {
        None => c2 == c && !loss,
        Some(m) => if loss { drop_rel(c, c2, from, abs_msg(m)) }
                   else { exists|a1: Automerge, s1: State| #[trigger] recv_core(c, c2, 1 - from, false, m, a1, s1) },
    }
}
pub open spec fn cround_ok(c0: Cfg, c6: Cfg, cr: CRound) -> bool {
    step_tmo(c0, cr.c1, 0) && step_tmo(cr.c1, cr.c2, 1)
    && gen_rel_r(cr.c2, cr.c3, 0, cr.ra) && gen_rel_r(cr.c3, cr.c4, 1, cr.rb)
    && deliver(cr.c4, cr.c5, 0, cr.ra, cr.lossa) && deliver(cr.c5, c6, 1, cr.rb, cr.lossb)
}
pub open spec fn cr_good(cr: CRound) -> bool { !cr.lossa && !cr.lossb }

pub proof fn lemma_tmo_model(c: Cfg, c2: Cfg, who: int)
    requires cfg_wf(c), who == 0 || who == 1, step_tmo(c, c2, who),
    ensures cfg_wf(c2), cfg_d(c2) == cfg_d(c), cfg_n(c2) == cfg_n(c),
        M::next(cfg_d(c), cfg_n(c), abs_cfg(c), M::Step::Timeout { who }, abs_cfg(c2)),
{
    let d = cfg_d(c); let n = cfg_n(c); let w = abs_cfg(c); let w2 = abs_cfg(c2);
    let s1 = choose|s1: State| tmo_rel(c, c2, who, s1);
    assert(w.peers.len() == 2);
    assert(cfg_peer_ok(c, who) && cfg_peer_ok(c, 1 - who));
    assert(abs_peer(c.a[who], s1) == M::tmo(abs_peer(c.a[who], c.s[who])));
    assert(w2.peers =~= w.peers.update(who, M::tmo(w.peers[who])));
    assert(M::next(d, n, w, M::Step::Timeout { who }, w2));
    assert(cfg_peer_ok(c2, who)); assert(cfg_peer_ok(c2, 1 - who));
}

pub proof fn lemma_gen_model(c: Cfg, c2: Cfg, who: int, r: Option<Message>)
    requires cfg_wf(c), who == 0 || who == 1, gen_rel_r(c, c2, who, r),
    ensures cfg_wf(c2), cfg_d(c2) == cfg_d(c), cfg_n(c2) == cfg_n(c),
        exists|bloom: ISet<int>, isdoc: bool| {
            &&& M::next(cfg_d(c), cfg_n(c), abs_cfg(c), #[trigger] M::gstep(who, bloom, fake_of(c.s[who]), isdoc), abs_cfg(c2))
            &&& (match r {
                Some(m) => M::gen_x(cfg_d(c), cfg_n(c), abs_peer(c.a[who], c.s[who]), bloom, fake_of(c.s[who]), isdoc).1 == Some(abs_msg(m)),
                None => M::gen_x(cfg_d(c), cfg_n(c), abs_peer(c.a[who], c.s[who]), bloom, fake_of(c.s[who]), isdoc).1 is None,
            })
        },
        // PROVED (not assumed): a generated message is acceptable to receive_sync_message of the other peer
        (match r { Some(m) => forall|a: Automerge| a_n(a) == cfg_n(c) ==> msg_wf(m, a), None => true }),
{
    let d = cfg_d(c); let n = cfg_n(c);
    let s1 = choose|s1: State| gen_rel(c, c2, who, s1, r);
    let w = abs_cfg(c); let w2 = abs_cfg(c2);
    assert(w.peers.len() == 2);
    assert(cfg_peer_ok(c, who) && cfg_peer_ok(c, 1 - who));
    let a = c.a[who]; let p = abs_peer(a, c.s[who]);
    assert(a_deps(a) == d && a_n(a) == n);
    assert(a_wf(a));
    let (bloom, send, pay) = choose|bloom: ISet<int>, send: ISet<int>, pay: ISet<int>| {
        &&& a_doc(a).difference(M::closure(a_deps(a), a_n(a), vset(c.s[who].shared_heads@))).subset_of(bloom)
        &&& send_ok(a, p, send, pay)
        &&& abs_peer(a, s1) == (#[trigger] M::gen_s(a_deps(a), a_n(a), p, bloom, fake_of(c.s[who]), send, pay)).0
        &&& gen_msg_ok(p, r, M::gen_s(a_deps(a), a_n(a), p, bloom, fake_of(c.s[who]), send, pay).1) };
    let fake = fake_of(c.s[who]);
    let isdoc = !(send == M::send_set(d, n, p) && pay == send);
    assert(M::gen_x(d, n, p, bloom, fake, isdoc) == M::gen_s(d, n, p, bloom, fake, send, pay)) by {
        if isdoc { assert(send == a_doc(a) && pay == M::doc_pay(p)); }
    }
    let g = M::gen_s(d, n, p, bloom, fake, send, pay);
    assert(M::next(d, n, w, M::gstep(who, bloom, fake, isdoc), w2)) by {
        assert(p == w.peers[who]);
        assert(w2.peers =~= w.peers.update(who, g.0));
        match r { Some(m) => { assert(g.1 == Some(abs_msg(m))); }, None => { assert(g.1 is None); } }
    }
    assert(cfg_wf(c2)) by { assert(c2.s.len() == 2 && c2.net.len() == 2); assert(cfg_peer_ok(c2, who)); assert(cfg_peer_ok(c2, 1 - who)); }
    match r {
        Some(m) => {
            assert(pay.subset_of(M::doc_pay(p))) by { if !isdoc { lemma_hts_subset(d, n, a_doc(a), if p.their_have is Some { p.their_have->Some_0 } else { Seq::empty() }, ISet::empty()); } }
            M::lemma_gens_props(d, n, p, bloom, fake, send, pay);
            assert(g.1 == Some(abs_msg(m)));
            assert forall|a2: Automerge| a_n(a2) == n implies msg_wf(m, a2) by {
                assert(M::bounded(chunk_set(m.changes), a_n(a2)));
                assert(m.have@.len() <= 1);
                assert(chained(chunk_set(m.changes))) by { reveal(chained); assert(chunk_set(m.changes).subset_of(M::doc_pay(p))); }
            }
        }
        None => {}
    }
}

pub proof fn lemma_recv_model(c: Cfg, c2: Cfg, who: int, msg: Message, a1: Automerge, s1: State)
    requires cfg_wf(c), who == 0 || who == 1, recv_core(c, c2, who, false, msg, a1, s1),
    ensures cfg_wf(c2), cfg_d(c2) == cfg_d(c), cfg_n(c2) == cfg_n(c),
        M::next(cfg_d(c), cfg_n(c), abs_cfg(c), M::Step::Recv { who, m: abs_msg(msg), s2: a_doc(a1), keep: false }, abs_cfg(c2)),
{
    let d = cfg_d(c); let n = cfg_n(c); let w = abs_cfg(c); let w2 = abs_cfg(c2);
    assert(w.peers.len() == 2);
    assert(cfg_peer_ok(c, who) && cfg_peer_ok(c, 1 - who));
    let p = abs_peer(c.a[who], c.s[who]); let m = abs_msg(msg); let s2 = a_doc(a1);
    assert(a_deps(c.a[who]) == d && a_n(c.a[who]) == n);
    assert(w2.peers =~= w.peers.update(who, M::recv(d, n, p, m, s2)));
    assert(M::next(d, n, w, M::Step::Recv { who, m, s2, keep: false }, w2));
    assert(a_deps(a1) == d && a_n(a1) == n);
    assert(c2.s.len() == 2 && c2.a.len() == 2 && c2.net.len() == 2);
    assert(cfg_peer_ok(c2, who)); assert(cfg_peer_ok(c2, 1 - who));
}

pub proof fn lemma_drop_model(c: Cfg, c2: Cfg, who: int, m: M::Msg)
    requires cfg_wf(c), who == 0 || who == 1, drop_rel(c, c2, who, m),
    ensures cfg_wf(c2), cfg_d(c2) == cfg_d(c), cfg_n(c2) == cfg_n(c),
        M::next(cfg_d(c), cfg_n(c), abs_cfg(c), M::Step::Drop { who, m }, abs_cfg(c2)),
{
    let w = abs_cfg(c); let w2 = abs_cfg(c2);
    assert(w.peers.len() == 2);
    assert(w2.peers =~= w.peers);
    assert(w2 == M::apply(cfg_d(c), cfg_n(c), w, M::Step::Drop { who, m })) by { assert(w2.net =~= c.net.update(who, c.net[who].remove(m))); }
}

pub open spec fn s2_of(c: Cfg, c2: Cfg, who: int, m: Message) -> ISet<int> {
    a_doc((choose|a1s: (Automerge, State)| recv_core(c, c2, who, false, m, a1s.0, a1s.1)).0)
}
pub open spec fn rp_of_round(cr: CRound, c6: Cfg, ba: ISet<int>, fa: bool, da: bool, bb: ISet<int>, fb: bool, db: bool) -> M::RP {
    M::RP { ba, fa, da, bb, fb, db,
        s2a: match cr.rb { Some(m) => if cr.lossb { ISet::empty() } else { s2_of(cr.c5, c6, 0, m) }, None => ISet::empty() },
        s2b: match cr.ra { Some(m) => if cr.lossa { ISet::empty() } else { s2_of(cr.c4, cr.c5, 1, m) }, None => ISet::empty() },
        lossa: cr.lossa, lossb: cr.lossb }
}

// A code round is a model round (for some choice of Bloom filters, send modes and drain results).
pub proof fn lemma_round_code(c0: Cfg, c6: Cfg, cr: CRound)
    requires cfg_wf(c0), cround_ok(c0, c6, cr),
    ensures cfg_wf(c6), cfg_d(c6) == cfg_d(c0), cfg_n(c6) == cfg_n(c0),
        exists|rp: M::RP| M::rvalid(cfg_d(c0), cfg_n(c0), abs_cfg(c0), rp)
            && abs_cfg(c6) == M::rw6(cfg_d(c0), cfg_n(c0), abs_cfg(c0), rp) && (M::good(rp) <==> cr_good(cr)),
{
    let d = cfg_d(c0); let n = cfg_n(c0); let w0 = abs_cfg(c0);
    lemma_tmo_model(c0, cr.c1, 0);
    lemma_tmo_model(cr.c1, cr.c2, 1);
    lemma_gen_model(cr.c2, cr.c3, 0, cr.ra);
    lemma_gen_model(cr.c3, cr.c4, 1, cr.rb);
    let (ba, da) = choose|bloom: ISet<int>, isdoc: bool| {
        &&& M::next(cfg_d(cr.c2), cfg_n(cr.c2), abs_cfg(cr.c2), #[trigger] M::gstep(0, bloom, fake_of(cr.c2.s[0]), isdoc), abs_cfg(cr.c3))
        &&& (match cr.ra {
            Some(m) => M::gen_x(cfg_d(cr.c2), cfg_n(cr.c2), abs_peer(cr.c2.a[0], cr.c2.s[0]), bloom, fake_of(cr.c2.s[0]), isdoc).1 == Some(abs_msg(m)),
            None => M::gen_x(cfg_d(cr.c2), cfg_n(cr.c2), abs_peer(cr.c2.a[0], cr.c2.s[0]), bloom, fake_of(cr.c2.s[0]), isdoc).1 is None }) };
    let (bb, db) = choose|bloom: ISet<int>, isdoc: bool| {
        &&& M::next(cfg_d(cr.c3), cfg_n(cr.c3), abs_cfg(cr.c3), #[trigger] M::gstep(1, bloom, fake_of(cr.c3.s[1]), isdoc), abs_cfg(cr.c4))
        &&& (match cr.rb {
            Some(m) => M::gen_x(cfg_d(cr.c3), cfg_n(cr.c3), abs_peer(cr.c3.a[1], cr.c3.s[1]), bloom, fake_of(cr.c3.s[1]), isdoc).1 == Some(abs_msg(m)),
            None => M::gen_x(cfg_d(cr.c3), cfg_n(cr.c3), abs_peer(cr.c3.a[1], cr.c3.s[1]), bloom, fake_of(cr.c3.s[1]), isdoc).1 is None }) };
    let fa = fake_of(cr.c2.s[0]); let fb = fake_of(cr.c3.s[1]);
    let rp = rp_of_round(cr, c6, ba, fa, da, bb, fb, db);
    assert(cfg_d(cr.c1) == d && cfg_d(cr.c2) == d && cfg_d(cr.c3) == d && cfg_d(cr.c4) == d);
    assert(cfg_n(cr.c1) == n && cfg_n(cr.c2) == n && cfg_n(cr.c3) == n && cfg_n(cr.c4) == n);
    assert(abs_cfg(cr.c1) == M::rw1(d, n, w0));
    assert(abs_cfg(cr.c2) == M::rw2(d, n, w0));
    assert(abs_cfg(cr.c3) == M::rw3(d, n, w0, rp));
    assert(abs_cfg(cr.c4) == M::rw4(d, n, w0, rp));
    assert(abs_cfg(cr.c2).peers[0] == abs_peer(cr.c2.a[0], cr.c2.s[0]));
    assert(abs_cfg(cr.c3).peers[1] == abs_peer(cr.c3.a[1], cr.c3.s[1]));
    assert(M::msg_a(d, n, w0, rp) == M::gen_x(d, n, abs_cfg(cr.c2).peers[0], ba, fa, da).1);
    assert(M::msg_b(d, n, w0, rp) == M::gen_x(d, n, abs_cfg(cr.c3).peers[1], bb, fb, db).1);
    assert(cfg_wf(cr.c5) && cfg_d(cr.c5) == d && cfg_n(cr.c5) == n && abs_cfg(cr.c5) == M::rw5(d, n, w0, rp)
        && (match M::msg_a(d, n, w0, rp) { Some(m) => M::guard(d, n, abs_cfg(cr.c4), M::st5(rp, m)), None => true })) by {
        match cr.ra {
            Some(m) => {
                if cr.lossa { lemma_drop_model(cr.c4, cr.c5, 0, abs_msg(m)); }
                else {
                    let (a1, s1) = choose|a1: Automerge, s1: State| recv_core(cr.c4, cr.c5, 1, false, m, a1, s1);
                    lemma_recv_model(cr.c4, cr.c5, 1, m, a1, s1);
                    assert(rp.s2b == a_doc(a1));
                }
            }
            None => { assert(cr.c5 == cr.c4); }
        }
    }
    assert(cfg_wf(c6) && cfg_d(c6) == d && cfg_n(c6) == n && abs_cfg(c6) == M::rw6(d, n, w0, rp)
        && (match M::msg_b(d, n, w0, rp) { Some(m) => M::guard(d, n, abs_cfg(cr.c5), M::st6(rp, m)), None => true })) by {
        match cr.rb {
            Some(m) => {
                if cr.lossb { lemma_drop_model(cr.c5, c6, 1, abs_msg(m)); }
                else {
                    let (a1, s1) = choose|a1: Automerge, s1: State| recv_core(cr.c5, c6, 0, false, m, a1, s1);
                    lemma_recv_model(cr.c5, c6, 0, m, a1, s1);
                    assert(rp.s2a == a_doc(a1));
                }
            }
            None => { assert(c6 == cr.c5); }
        }
    }
    assert(M::rvalid(d, n, w0, rp)) by {
        assert(M::guard(d, n, w0, M::Step::Timeout { who: 0 }));
        assert(M::guard(d, n, M::rw1(d, n, w0), M::Step::Timeout { who: 1 }));
        assert(M::guard(d, n, M::rw2(d, n, w0), M::gstep(0, ba, fa, da)));
        assert(M::guard(d, n, M::rw3(d, n, w0, rp), M::gstep(1, bb, fb, db)));
    }
    assert(M::good(rp) == cr_good(cr));
}

// ---- the run, its fairness, and the theorem
pub open spec fn code_rounds(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound) -> bool {
    forall|k: nat| #![trigger crs(k)] cround_ok(cs(k), cs((k + 1) as nat), crs(k))
}
// same fairness as the model's `fair_lossy`: infinitely often, 4 consecutive rounds lose nothing
pub open spec fn code_win4(crs: spec_fn(nat) -> CRound, m: nat) -> bool {
    exists|k: nat| #![trigger crs(k)] k >= m && cr_good(crs(k)) && cr_good(crs((k + 1) as nat))
        && cr_good(crs((k + 2) as nat)) && cr_good(crs((k + 3) as nat))
}
pub open spec fn code_fair(crs: spec_fn(nat) -> CRound) -> bool { forall|m: nat| #[trigger] code_win4(crs, m) }

// Start of a live session: as session_start, plus what the model's extra invariant `xinv` needs. A fresh State
// (State::new) has these; a document may hold a queue only of changes the other peer has.
pub open spec fn live_start(c: Cfg) -> bool {
    session_start(c)
    && (forall|i: int| 0 <= i < 2 ==> #[trigger] c.s[i].shared_heads@.len() == 0 && c.s[i].their_have is None
        && a_queue(c.a[i]).subset_of(a_doc(c.a[1 - i])))
}
pub proof fn lemma_live_start_sinv(c: Cfg)
    requires live_start(c), ensures M::sinv(cfg_d(c), cfg_n(c), abs_cfg(c)),
{
    lemma_session_inv(c);
    let d = cfg_d(c); let n = cfg_n(c); let w = abs_cfg(c);
    assert(w.peers.len() == 2);
    assert forall|i: int| 0 <= i < 2 implies M::xinv_p(d, n, w, i) by {
        assert(cfg_peer_ok(c, i));
        assert(a_wf(c.a[i]));
        assert(w.peers[i].their_have is None);
        assert(vset(c.s[i].shared_heads@) =~= ISet::<int>::empty());
        assert(w.peers[i].queue == a_queue(c.a[i]));
        assert(w.peers[1 - i].doc == a_doc(c.a[1 - i]));
        assert(M::bounded(w.peers[i].queue, n)) by { assert(a_n(c.a[i]) == n); }
    }
}

pub open spec fn rp_run(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound, k: nat) -> M::RP {
    choose|rp: M::RP| M::rvalid(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), rp)
        && abs_cfg(cs((k + 1) as nat)) == M::rw6(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), rp) && (M::good(rp) <==> cr_good(crs(k)))
}
pub proof fn lemma_rounds_wf(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound, k: nat)
    requires cfg_wf(cs(0)), code_rounds(cs, crs),
    ensures cfg_wf(cs(k)), cfg_d(cs(k)) == cfg_d(cs(0)), cfg_n(cs(k)) == cfg_n(cs(0)),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_rounds_wf(cs, crs, j);
        assert(cround_ok(cs(j), cs((j + 1) as nat), crs(j)));
        lemma_round_code(cs(j), cs(k), crs(j));
    }
}

// THEOREM (liveness of the code).  Take a live session start and any run made of code rounds (every call is to the
// copied generate_sync_message / receive_sync_message / on_timeout; each generate may send the whole document), in
// which infinitely often 4 consecutive rounds lose no message.  Then some configuration has equal documents.
// Assumed: receive returns Ok on the messages it gets (they are always the peer's own generated messages); read-only
// mode is off; a shared deps function and bound n; live_start.
pub proof fn theorem_code_liveness(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound)
    requires live_start(cs(0)), code_rounds(cs, crs), code_fair(crs),
    ensures exists|K: nat| #![trigger cs(K)] a_doc(cs(K).a[0]) == a_doc(cs(K).a[1]),
{
    let d = cfg_d(cs(0)); let n = cfg_n(cs(0));
    let ws = |k: nat| abs_cfg(cs(k));
    let rps = |k: nat| rp_run(cs, crs, k);
    lemma_live_start_sinv(cs(0));
    assert(M::wf(d, n)) by { assert(cfg_peer_ok(cs(0), 0)); assert(a_wf(cs(0).a[0])); }
    assert forall|k: nat| #![trigger rps(k)] M::rvalid(d, n, ws(k), rps(k)) && ws((k + 1) as nat) == M::rw6(d, n, ws(k), rps(k)) by {
        lemma_rounds_wf(cs, crs, k);
        assert(cround_ok(cs(k), cs((k + 1) as nat), crs(k)));
        lemma_round_code(cs(k), cs((k + 1) as nat), crs(k));
        let rp = rp_run(cs, crs, k);
        assert(M::rvalid(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), rp));
    }
    assert(M::run_ok(d, n, ws, rps));
    assert forall|m: nat| #[trigger] M::win4(rps, m) by {
        assert(code_win4(crs, m));
        let k = choose|k: nat| #![trigger crs(k)] k >= m && cr_good(crs(k)) && cr_good(crs((k + 1) as nat))
            && cr_good(crs((k + 2) as nat)) && cr_good(crs((k + 3) as nat));
        assert(M::good(rps(k)) && M::good(rps((k + 1) as nat)) && M::good(rps((k + 2) as nat)) && M::good(rps((k + 3) as nat))) by {
            let _ = rps(k); let _ = rps((k + 1) as nat); let _ = rps((k + 2) as nat); let _ = rps((k + 3) as nat);
            lemma_rounds_wf(cs, crs, k); lemma_rounds_wf(cs, crs, (k + 1) as nat);
            lemma_rounds_wf(cs, crs, (k + 2) as nat); lemma_rounds_wf(cs, crs, (k + 3) as nat);
            lemma_round_code(cs(k), cs((k + 1) as nat), crs(k));
            lemma_round_code(cs((k + 1) as nat), cs((k + 2) as nat), crs((k + 1) as nat));
            lemma_round_code(cs((k + 2) as nat), cs((k + 3) as nat), crs((k + 2) as nat));
            lemma_round_code(cs((k + 3) as nat), cs((k + 4) as nat), crs((k + 3) as nat));
        }
    }
    assert(M::fair_lossy(rps));
    M::theorem_liveness(d, n, ws, rps);
    let K = choose|K: nat| #![trigger ws(K)] ws(K).peers[0].doc == ws(K).peers[1].doc;
    assert(a_doc(cs(K).a[0]) == a_doc(cs(K).a[1]));
}


// =====================================================================================
// Part F (vlm47_amcode#7, sched): WEAKENING THE LOCK-STEP ASSUMPTION.  A run is a sequence of BLOCKS; a block is
// either a code round (Part E) or ONE arbitrary code step by either peer other than a local edit: a call to
// generate_sync_message, to receive_sync_message on ANY message in the other peer's network (stale, reordered,
// duplicate with keep == true), to on_timeout, or a drop.  Peers need not alternate, and need not run in step.
// Fairness (TLA-style "infinitely often") is only: infinitely often, 4 consecutive blocks are loss-free rounds.
// =====================================================================================
pub open spec fn step_any_p(c: Cfg, c2: Cfg, who: int, keep: bool) -> bool {
    (who == 0 || who == 1) && (step_gen_r(c, c2, who) || step_recv(c, c2, who, keep) || step_tmo(c, c2, who) || step_drop(c, c2, who))
}
// a generate call; its ensures give out_wf(r) because needs_reset is false (cfg_peer_ok), as in Part E
pub open spec fn step_gen_r(c: Cfg, c2: Cfg, who: int) -> bool { exists|r: Option<Message>| gen_rel_r(c, c2, who, r) }
pub open spec fn code_next_p(c: Cfg, c2: Cfg) -> bool { exists|who: int, keep: bool| step_any_p(c, c2, who, keep) }

// as lemma_code_step, for a non-edit step; the model step is passive.
pub proof fn lemma_code_step_p(c: Cfg, c2: Cfg)
    requires cfg_wf(c), code_next_p(c, c2),
    ensures cfg_wf(c2), cfg_d(c2) == cfg_d(c), cfg_n(c2) == cfg_n(c),
        exists|st: M::Step| M::next(cfg_d(c), cfg_n(c), abs_cfg(c), st, abs_cfg(c2)) && M::passive_step(st),
{
    let d = cfg_d(c); let n = cfg_n(c);
    let (who, keep0) = choose|who: int, keep: bool| step_any_p(c, c2, who, keep);
    let w = abs_cfg(c); let w2 = abs_cfg(c2);
    assert(w.peers.len() == 2);
    assert(cfg_peer_ok(c, who) && cfg_peer_ok(c, 1 - who));
    if step_gen_r(c, c2, who) {
        let r = choose|r: Option<Message>| gen_rel_r(c, c2, who, r);
        lemma_gen_model(c, c2, who, r);
        let (bloom, isdoc) = choose|bloom: ISet<int>, isdoc: bool|
            M::next(cfg_d(c), cfg_n(c), abs_cfg(c), #[trigger] M::gstep(who, bloom, fake_of(c.s[who]), isdoc), abs_cfg(c2));
        let st = M::gstep(who, bloom, fake_of(c.s[who]), isdoc);
        assert(M::passive_step(st));
    } else if step_recv(c, c2, who, keep0) {
        let keep = keep0;
        let (msg, a1, s1) = choose|msg: Message, a1: Automerge, s1: State| recv_rel(c, c2, who, keep, msg, a1, s1);
        let p = abs_peer(c.a[who], c.s[who]); let m = abs_msg(msg); let s2 = a_doc(a1);
        let st = M::Step::Recv { who, m, s2, keep };
        assert(M::next(d, n, w, st, w2)) by {
            assert(a_deps(c.a[who]) == d && a_n(c.a[who]) == n);
            assert(w2.peers =~= w.peers.update(who, M::recv(d, n, p, m, s2)));
        }
        assert(cfg_wf(c2)) by {
            assert(a_deps(a1) == d && a_n(a1) == n);
            assert(c2.s.len() == 2 && c2.a.len() == 2 && c2.net.len() == 2);
            assert(cfg_peer_ok(c2, who)); assert(cfg_peer_ok(c2, 1 - who));
        }
        assert(cfg_d(c2) == d && cfg_n(c2) == n) by { assert(a_deps(a1) == d && a_n(a1) == n); }
        assert(M::passive_step(st));
    } else if step_tmo(c, c2, who) {
        lemma_tmo_model(c, c2, who);
        let st = M::Step::Timeout { who };
        assert(M::passive_step(st));
    } else {
        let m = choose|m: M::Msg| drop_rel(c, c2, who, m);
        lemma_drop_model(c, c2, who, m);
        let st = M::Step::Drop { who, m };
        assert(M::passive_step(st));
    }
}

pub open spec fn cblk_ok(c: Cfg, c2: Cfg, isr: bool, cr: CRound) -> bool {
    if isr { cround_ok(c, c2, cr) } else { code_next_p(c, c2) }
}
pub open spec fn cblocks(cs: spec_fn(nat) -> Cfg, isr: spec_fn(nat) -> bool, crs: spec_fn(nat) -> CRound) -> bool {
    forall|k: nat| #![trigger crs(k)] cblk_ok(cs(k), cs((k + 1) as nat), isr(k), crs(k))
}
pub open spec fn cgr(isr: spec_fn(nat) -> bool, crs: spec_fn(nat) -> CRound, k: nat) -> bool { isr(k) && cr_good(crs(k)) }
pub open spec fn cgwin4(isr: spec_fn(nat) -> bool, crs: spec_fn(nat) -> CRound, m: nat) -> bool {
    exists|k: nat| #![trigger crs(k)] k >= m && cgr(isr, crs, k) && cgr(isr, crs, (k + 1) as nat)
        && cgr(isr, crs, (k + 2) as nat) && cgr(isr, crs, (k + 3) as nat)
}
pub open spec fn cgfair(isr: spec_fn(nat) -> bool, crs: spec_fn(nat) -> CRound) -> bool { forall|m: nat| #[trigger] cgwin4(isr, crs, m) }

pub proof fn lemma_blocks_wf(cs: spec_fn(nat) -> Cfg, isr: spec_fn(nat) -> bool, crs: spec_fn(nat) -> CRound, k: nat)
    requires cfg_wf(cs(0)), cblocks(cs, isr, crs),
    ensures cfg_wf(cs(k)), cfg_d(cs(k)) == cfg_d(cs(0)), cfg_n(cs(k)) == cfg_n(cs(0)),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_blocks_wf(cs, isr, crs, j);
        assert(cblk_ok(cs(j), cs((j + 1) as nat), isr(j), crs(j)));
        if isr(j) { lemma_round_code(cs(j), cs(k), crs(j)); } else { lemma_code_step_p(cs(j), cs(k)); }
    }
}

pub open spec fn bl_rp(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound, k: nat) -> M::RP { rp_run(cs, crs, k) }
pub open spec fn bl_st(cs: spec_fn(nat) -> Cfg, k: nat) -> M::Step {
    choose|st: M::Step| M::next(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), st, abs_cfg(cs((k + 1) as nat))) && M::passive_step(st)
}

// THEOREM (liveness of the code under arbitrary interleaving).  Start: live_start.  Run: any sequence of blocks
// (code rounds, or single non-edit code steps by either peer on any message, in any order).  Fairness: infinitely often
// 4 consecutive blocks are loss-free code rounds.  Conclusion: some configuration has equal documents.
pub proof fn theorem_code_gliveness(cs: spec_fn(nat) -> Cfg, isr: spec_fn(nat) -> bool, crs: spec_fn(nat) -> CRound)
    requires live_start(cs(0)), cblocks(cs, isr, crs), cgfair(isr, crs),
    ensures exists|K: nat| #![trigger cs(K)] a_doc(cs(K).a[0]) == a_doc(cs(K).a[1]),
{
    let d = cfg_d(cs(0)); let n = cfg_n(cs(0));
    let ws = |k: nat| abs_cfg(cs(k));
    let rps = |k: nat| bl_rp(cs, crs, k);
    let sts = |k: nat| bl_st(cs, k);
    lemma_live_start_sinv(cs(0));
    assert(M::wf(d, n)) by { assert(cfg_peer_ok(cs(0), 0)); assert(a_wf(cs(0).a[0])); }
    assert forall|k: nat| #![trigger rps(k)] M::blk_ok(d, n, ws(k), isr(k), rps(k), sts(k), ws((k + 1) as nat)) by {
        lemma_blocks_wf(cs, isr, crs, k);
        assert(cblk_ok(cs(k), cs((k + 1) as nat), isr(k), crs(k)));
        if isr(k) {
            lemma_round_code(cs(k), cs((k + 1) as nat), crs(k));
            let rp = rp_run(cs, crs, k);
            assert(M::rvalid(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), rp));
        } else {
            lemma_code_step_p(cs(k), cs((k + 1) as nat));
            let st = bl_st(cs, k);
            assert(M::next(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), st, abs_cfg(cs((k + 1) as nat))) && M::passive_step(st));
        }
    }
    assert(M::grun_ok(d, n, ws, isr, rps, sts));
    assert forall|m: nat| #[trigger] M::gwin4(isr, rps, m) by {
        assert(cgwin4(isr, crs, m));
        let k = choose|k: nat| #![trigger crs(k)] k >= m && cgr(isr, crs, k) && cgr(isr, crs, (k + 1) as nat)
            && cgr(isr, crs, (k + 2) as nat) && cgr(isr, crs, (k + 3) as nat);
        let _ = rps(k); let _ = rps((k + 1) as nat); let _ = rps((k + 2) as nat); let _ = rps((k + 3) as nat);
        let k1 = (k + 1) as nat; let k2 = (k + 2) as nat; let k3 = (k + 3) as nat;
        lemma_blocks_wf(cs, isr, crs, k); lemma_blocks_wf(cs, isr, crs, k1);
        lemma_blocks_wf(cs, isr, crs, k2); lemma_blocks_wf(cs, isr, crs, k3);
        lemma_round_code(cs(k), cs(k1), crs(k)); lemma_round_code(cs(k1), cs(k2), crs(k1));
        lemma_round_code(cs(k2), cs(k3), crs(k2)); lemma_round_code(cs(k3), cs((k3 + 1) as nat), crs(k3));
        assert(M::gr(isr, rps, k) && M::gr(isr, rps, (k + 1) as nat) && M::gr(isr, rps, (k + 2) as nat) && M::gr(isr, rps, (k + 3) as nat));
    }
    assert(M::gfair(isr, rps));
    M::theorem_gliveness_sinv(d, n, ws, isr, rps, sts);
    let K = choose|K: nat| #![trigger ws(K)] ws(K).peers[0].doc == ws(K).peers[1].doc;
    assert(a_doc(cs(K).a[0]) == a_doc(cs(K).a[1]));
}


// =====================================================================================
// Part G (vlm47_amcode edits): LIVENESS OF THE CODE WITH EDITS DURING THE RUN.  A block is a code round (Part E) or
// ONE code step (`code_next`: generate, receive, timeout, drop, or a local edit `step_edit`), in any order and number.
// Fairness counts only the round blocks: infinitely often, 4 consecutive blocks are loss-free rounds.
// The local edit is still the trusted `edit_rel` (no code for it); everything else is the copied code.
// =====================================================================================
pub open spec fn code_blk(c: Cfg, c2: Cfg, isr: bool, cr: CRound) -> bool {
    if isr { cround_ok(c, c2, cr) } else { code_next(c, c2) }
}
pub open spec fn code_blocks(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound, isr: spec_fn(nat) -> bool) -> bool {
    forall|k: nat| #![trigger crs(k)] code_blk(cs(k), cs((k + 1) as nat), isr(k), crs(k))
}
pub open spec fn cgr_e(crs: spec_fn(nat) -> CRound, isr: spec_fn(nat) -> bool, k: nat) -> bool { isr(k) && cr_good(crs(k)) }
pub open spec fn code_gwin4(crs: spec_fn(nat) -> CRound, isr: spec_fn(nat) -> bool, m: nat) -> bool {
    exists|k: nat| #![trigger crs(k)] k >= m && cgr_e(crs, isr, k) && cgr_e(crs, isr, (k + 1) as nat)
        && cgr_e(crs, isr, (k + 2) as nat) && cgr_e(crs, isr, (k + 3) as nat)
}
pub open spec fn code_gfair(crs: spec_fn(nat) -> CRound, isr: spec_fn(nat) -> bool) -> bool { forall|m: nat| #[trigger] code_gwin4(crs, isr, m) }
pub open spec fn cfg_eq_from(cs: spec_fn(nat) -> Cfg, K: nat) -> bool {
    forall|j: nat| j >= K ==> a_doc(#[trigger] cs(j).a[0]) == a_doc(cs(j).a[1])
}

// a code step keeps cfg_wf and the shared deps function and bound
pub proof fn lemma_code_step_dn(c: Cfg, c2: Cfg)
    requires cfg_wf(c), code_next(c, c2), ensures cfg_wf(c2), cfg_d(c2) == cfg_d(c), cfg_n(c2) == cfg_n(c),
{
    lemma_code_step(c, c2);
    let (who, keep0) = choose|who: int, keep: bool| step_any(c, c2, who, keep);
    assert(cfg_peer_ok(c, who));
    if step_recv(c, c2, who, keep0) {
        let (msg, a1, s1) = choose|msg: Message, a1: Automerge, s1: State| recv_rel(c, c2, who, keep0, msg, a1, s1);
        assert(c2.a == c.a.update(who, a1));
        assert(a_deps(a1) == a_deps(c.a[who]) && a_n(a1) == a_n(c.a[who]));
        assert(c2.a[who] == a1);
    } else if step_edit(c, c2, who) && !step_gen(c, c2, who) && !step_tmo(c, c2, who) && !step_drop(c, c2, who) {
        let (a1, ch) = choose|a1: Automerge, ch: int| edit_rel(c, c2, who, a1, ch);
        assert(c2.a == c.a.update(who, a1));
        assert(c2.a[who] == a1);
    } else {
        if step_gen(c, c2, who) { let (s1, r) = choose|s1: State, r: Option<Message>| gen_rel(c, c2, who, s1, r); }
        if step_tmo(c, c2, who) { let s1 = choose|s1: State| tmo_rel(c, c2, who, s1); }
        if step_drop(c, c2, who) { let m = choose|m: M::Msg| drop_rel(c, c2, who, m); }
        assert(c2.a == c.a);
    }
    assert(cfg_d(c2) == cfg_d(c) && cfg_n(c2) == cfg_n(c)) by {
        assert(cfg_peer_ok(c, 0) && cfg_peer_ok(c, 1));
        assert(a_deps(c2.a[who]) == a_deps(c.a[who]) && a_n(c2.a[who]) == a_n(c.a[who]));
        if who != 0 { assert(c2.a[0] == c.a[0]); }
    }
}
pub proof fn lemma_blocks_wf_e(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound, isr: spec_fn(nat) -> bool, k: nat)
    requires cfg_wf(cs(0)), code_blocks(cs, crs, isr),
    ensures cfg_wf(cs(k)), cfg_d(cs(k)) == cfg_d(cs(0)), cfg_n(cs(k)) == cfg_n(cs(0)),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_blocks_wf_e(cs, crs, isr, j);
        assert(code_blk(cs(j), cs((j + 1) as nat), isr(j), crs(j)));
        if isr(j) { lemma_round_code(cs(j), cs(k), crs(j)); } else { lemma_code_step_dn(cs(j), cs(k)); }
    }
}
pub open spec fn blk_rp(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound, k: nat) -> M::RP {
    choose|rp: M::RP| M::rvalid(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), rp)
        && abs_cfg(cs((k + 1) as nat)) == M::rw6(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), rp) && (M::good(rp) <==> cr_good(crs(k)))
}
pub open spec fn blk_st(cs: spec_fn(nat) -> Cfg, k: nat) -> M::Step {
    choose|st: M::Step| #[trigger] M::next(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), st, abs_cfg(cs((k + 1) as nat)))
}
// each code block is a model block (round with the chosen RP, or the chosen single step)
proof fn lemma_blk_model(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound, isr: spec_fn(nat) -> bool, k: nat)
    requires cfg_wf(cs(0)), code_blocks(cs, crs, isr),
    ensures M::eblk_ok(cfg_d(cs(0)), cfg_n(cs(0)), abs_cfg(cs(k)), isr(k), blk_rp(cs, crs, k), blk_st(cs, k), abs_cfg(cs((k + 1) as nat))),
        isr(k) ==> (M::good(blk_rp(cs, crs, k)) <==> cr_good(crs(k))),
{
    lemma_blocks_wf_e(cs, crs, isr, k);
    assert(code_blk(cs(k), cs((k + 1) as nat), isr(k), crs(k)));
    if isr(k) {
        lemma_round_code(cs(k), cs((k + 1) as nat), crs(k));
        let rp = blk_rp(cs, crs, k);
        assert(M::rvalid(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), rp));
    } else {
        lemma_code_step(cs(k), cs((k + 1) as nat));
        let st = blk_st(cs, k);
        assert(M::next(cfg_d(cs(k)), cfg_n(cs(k)), abs_cfg(cs(k)), st, abs_cfg(cs((k + 1) as nat))));
    }
}
// THEOREM (liveness of the code with edits).  Start: live_start.  Run: any sequence of blocks, each a code round or
// one code step (a local edit among them), any number of edits at any time.  Fairness: infinitely often 4
// consecutive blocks are loss-free rounds.  Then there is K such that for all j >= K the documents are equal.
// Assumed as in Part E, plus: the local edit conforms to the model's Edit (`edit_rel`, trusted).
pub proof fn theorem_code_liveness_edits(cs: spec_fn(nat) -> Cfg, crs: spec_fn(nat) -> CRound, isr: spec_fn(nat) -> bool)
    requires live_start(cs(0)), code_blocks(cs, crs, isr), code_gfair(crs, isr),
    ensures exists|K: nat| #[trigger] cfg_eq_from(cs, K),
{
    let d = cfg_d(cs(0)); let n = cfg_n(cs(0));
    let ws = |k: nat| abs_cfg(cs(k));
    let rps = |k: nat| blk_rp(cs, crs, k);
    let sts = |k: nat| blk_st(cs, k);
    lemma_live_start_sinv(cs(0));
    assert(M::wf(d, n)) by { assert(cfg_peer_ok(cs(0), 0)); assert(a_wf(cs(0).a[0])); }
    assert forall|k: nat| #![trigger rps(k)] M::eblk_ok(d, n, ws(k), isr(k), rps(k), sts(k), ws((k + 1) as nat)) by {
        lemma_blk_model(cs, crs, isr, k);
    }
    assert(M::egrun_ok(d, n, ws, isr, rps, sts));
    assert forall|m: nat| #[trigger] M::gwin4(isr, rps, m) by {
        assert(code_gwin4(crs, isr, m));
        let k = choose|k: nat| #![trigger crs(k)] k >= m && cgr_e(crs, isr, k) && cgr_e(crs, isr, (k + 1) as nat)
            && cgr_e(crs, isr, (k + 2) as nat) && cgr_e(crs, isr, (k + 3) as nat);
        lemma_blk_model(cs, crs, isr, k); lemma_blk_model(cs, crs, isr, (k + 1) as nat);
        lemma_blk_model(cs, crs, isr, (k + 2) as nat); lemma_blk_model(cs, crs, isr, (k + 3) as nat);
        let _ = rps(k); let _ = rps((k + 1) as nat); let _ = rps((k + 2) as nat); let _ = rps((k + 3) as nat);
        assert(M::gr(isr, rps, k) && M::gr(isr, rps, (k + 1) as nat) && M::gr(isr, rps, (k + 2) as nat) && M::gr(isr, rps, (k + 3) as nat));
    }
    assert(M::gfair(isr, rps));
    M::theorem_edits_liveness_sinv(d, n, ws, isr, rps, sts);
    let K = choose|K: nat| #[trigger] M::eq_from(ws, K);
    assert(cfg_eq_from(cs, K)) by {
        assert forall|j: nat| j >= K implies a_doc(#[trigger] cs(j).a[0]) == a_doc(cs(j).a[1]) by { assert(ws(j).peers[0].doc == ws(j).peers[1].doc); }
    }
}

} // verus!
