From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language FrameExecution FixedFrame MeasuredUpdate
  Decision DecisionTrace TruthTest.

(* Short-circuit a length call. A truth test can have its own
   effects even on the branch that does not call the length method. *)
Definition guarded_length {F} : decision unit F :=
  if_truth 0 (ThenRun (ReturnLength 0)) (ThenRun (ReturnConstant 0)).

Section Run.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : unit -> runtime_action W Id bool.
  Variable x : Id.
  Variable w : W.

  Definition guarded_exit (r : api_result bool Id) (mid : W) (k : nat)
      (out : outcome Id) (after : W) :=
    match r with
    | Returned true => k = 2 ∧ measure_returned m x mid out after
    | Returned false => k = 2 ∧ out = Returned 0%Z ∧ after = mid
    | Raised e => k = 1 ∧ out = Raised e ∧ after = mid
    end.

  Theorem guarded_length_run k out after :
    decision_run m ask (enter [x] [] guarded_length) (w,None) k out (after,pending_error out)
    <-> ∃ r mid, ask tt x w r mid ∧ guarded_exit r mid k out after.
  Proof.
    rewrite /guarded_length /if_truth /= (test_run m ask [x] [] tt 0 x _ _ _ _ _ _ eq_refl).
    split.
    - intros (r & mid & n & -> & Ha & Hrest). exists r, mid. split; first done.
      destruct r as [[|]|e]; apply body_run in Hrest.
      + by apply measure_frame in Hrest as [-> Hmeasured].
      + by apply (fixed_constant m [x] [] 0 mid) in Hrest as (-> & -> & [= ->]).
      + by apply finished_frame in Hrest as (-> & <- & [= <-]).
    - intros (r & mid & Ha & Hrest). destruct r as [[|]|e].
      + destruct Hrest as [-> Hmeasure]. exists (Returned true), mid, 1.
        split; first done. split; first done. apply body_run. by apply measure_frame.
      + destruct Hrest as (-> & -> & ->). exists (Returned false), mid, 1.
        split; first done. split; first done. apply body_run. by apply fixed_constant.
      + destruct Hrest as (-> & -> & ->). exists (Raised e), mid, 0.
        split; first done. split; first done. apply body_run. constructor.
  Qed.

  Corollary guarded_known b mid k out after :
    (∀ r final, ask tt x w r final <-> r = Returned b ∧ final = mid) ->
    (decision_run m ask (enter [x] [] guarded_length) (w,None) k out (after,pending_error out)
     <-> guarded_exit (Returned b) mid k out after).
  Proof.
    intros Htest. rewrite guarded_length_run. split.
    - intros (r & next & Ha & Hexit). by apply Htest in Ha as [-> ->].
    - intros Hexit. exists (Returned b), mid. split; last done. by apply Htest.
  Qed.
End Run.
