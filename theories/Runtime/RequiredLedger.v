From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram RequiredRead
  RequiredResult CacheProgram CacheLedger Ledger HookFetch RunLedger.

(* Install a diagnostic on a clear miss. The reporter sees the final
   state of the nullable operation. It can change that state while the
   separate indicator root leaves the ordinary root multiset alone. *)
Section Accounting.
  Context {S : Type} `{Countable Id}.
  Variable step : effect S (option Id) Id.
  Variable action : effect (world S Id) (option Id) Id.
  Variable explain : S -> Id * S.
  Hypothesis tracked : tracks ∅ (issued_roots id) step action.

  Definition public := required step (reported explain).
  Definition counted := required action (reported (counted_error explain)).

  Theorem account : tracks ∅ (issued_roots Some) public counted.
  Proof. apply track_required; [done|apply track_reject]. Qed.

  Theorem exact f s rs out t :
    implements step f -> run_read f explain s = (out,t) ->
    ∀ r u,counted (s,rs) r u ↔ r = out ∧ u = (t,register rs (issued Some out)).
  Proof.
    intros Hcode Hrun. exact (exact_run None Some public counted _ account
      (required_ok _ _ explain Hcode) s rs out t Hrun).
  Qed.

  (* A new pending exception replaces the absence of an object.
     All three paths restore exactly the ordinary occurrences the
     nullable operation would have left with the caller. *)
  Lemma roots (f : EffectProgram.program S (option Id) Id) s :
    issued Some (run_read f explain s).1 = issued id (f s).1.
  Proof.
    rewrite /run_read /EffectProgram.bind. by destruct (f s) as [[[x|]|e] t].
  Qed.

  Theorem expected f s rs out u :
    implements step f -> counted (s,rs) out u ->
    u.2 = register rs (issued id (f s).1).
  Proof.
    intros Hcode Hrun. destruct (run_read f explain s) as [r t] eqn:Hcodeout.
    have Hu := proj2 (proj1 (exact _ _ _ _ _ Hcode Hcodeout out u) Hrun). rewrite Hu.
    by rewrite -(roots f s) Hcodeout.
  Qed.
End Accounting.
