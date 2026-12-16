From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Palladium Require Import StatementSlots StatementTrace CatchDecision CatchJobs.

(* A target expression may raise outright, or it can produce a
   value which the runtime then rejects as a catch target. *)
Section Trace.
  Context {W Id : Type}.
  Variable policy : catch_policy W Id.
  Variable active : Id.
  Variable target : list Id -> effect W Id Id.
  Variable choose : bool -> local_effect W Id Id Id.
  Variable xs : list Id.
  Local Notation test := (test_catch policy active target xs).

  Lemma select_at w reply mid out t :
    effect_at test w reply mid ->
    match reply with
    | Returned b => transition_at (choose b xs) mid out t
    | Raised e => out = (xs,Raised e) ∧ t = mid
    end ->
    transition_at (select_catch policy active target choose xs) w out t.
  Proof.
    intros Htest Hstep answer after. split.
    - intros (a & u & Hrun & Hnext). apply Htest in Hrun as [-> ->].
      destruct reply as [b|e]; first by apply Hstep. naive_solver.
    - intros H. exists reply,mid. split; first by apply Htest.
      destruct reply as [b|e]; first by apply Hstep. naive_solver.
  Qed.

  Lemma test_failure w e t :
    test w (Raised e) t <->
    target xs w (Raised e) t ∨
    ∃ x u, target xs w (Returned x) u ∧ decide_catch policy active x u (Raised e) t.
  Proof. apply chain_raised. Qed.

  (* Context links belong to the raising operation. The dispatcher
     propagates its exact post-world without attaching a second
     context. A repeated exception object needs no self-link. *)
  Lemma test_context (context : W -> Id -> option Id) w :
    (∀ e u, target xs w (Raised e) u -> e = active ∨ context u e = Some active) ->
    (∀ x u e t, target xs w (Returned x) u ->
       invalid_target policy active x u e t -> e = active ∨ context t e = Some active) ->
    ∀ e t, test w (Raised e) t -> e = active ∨ context t e = Some active.
  Proof.
    intros Hguard Hreject e t Hrun. apply test_failure in Hrun as [H|H]; first by apply Hguard.
    destruct H as (x & u & Hx & Hr). apply match_invalid in Hr as (_ & _ & Hbad).
    exact (Hreject x u e t Hx Hbad).
  Qed.
End Trace.
