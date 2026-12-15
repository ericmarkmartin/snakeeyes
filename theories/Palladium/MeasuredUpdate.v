From Stdlib Require Import String ZArith Lia.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Named Lowering Correspondence Lockstep
  ReturnObject ReturnUpdate NamedUpdate UpdateTrace NamedTrace FrameLink FrameExecution.

Section Observe.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.

  Definition measure_returned y : effect W Z Id :=
    λ w out after, ∃ value, size_action m y w value after ∧ out = length_result value.

  Definition measure_after (first : effect W Id Id) := chain first measure_returned.

  Local Definition side := Sequential Finished finished (transition m) (language_laws m).

  Lemma measure_frame y w k out after :
    frame_steps m (Running [y] (ReturnLength 0)) (w,None) k
      (Finished out) (after,pending_error out) <->
    k = 1 ∧ measure_returned y w out after.
  Proof.
    destruct k; first by split; [inversion 1|intros [H _]].
    rewrite /frame_steps (sequential_more side). split.
    - intros (q & υ & Hstep & Hrest). cbv [advance side] in Hstep.
      inversion Hstep; subst.
      apply finished_frame in Hrest as [-> [<- [= <- _]]].
      split; first done. simpl in *. simplify_eq. by eexists.
    - intros ([= ->] & r & Hlength & ->).
      exists (Finished (length_result r)), (after,pending r).
      split; first by eapply LengthStep; [done|eassumption].
      destruct r; constructor.
  Qed.

  (* A successful object return adds delivery and one measurement.
     A propagated exception adds delivery alone. *)
  Theorem delivery_trace p w count out after :
    linked_run m (Callee p (ReturnLength 0)) (inl ((w,None),None))
      count out (after,pending_error out) <->
    ∃ steps r mid, frame_steps (return_model m) p ((w,None),None) steps
        (Finished (result_status r)) ((mid,result_channel r),pending_error r) ∧
      match r with
      | Returned y => count = steps + 2 ∧ measure_returned y mid out after
      | Raised e => count = steps + 1 ∧ out = Raised e ∧ after = mid
      end.
  Proof.
    rewrite run_callee. split.
    - intros (r & mid & a & b & -> & Hfirst & Hlast).
      exists a, r, mid. split; first done.
      destruct r as [y|e].
      + by apply measure_frame in Hlast as [-> Hresult].
      + apply finished_frame in Hlast as [-> [<- [= <-]]]. done.
    - intros (a & [y|e] & mid & Htrace & Hnext).
      + destruct Hnext as [-> Hmeasure]. exists (Returned y), mid, a, 1.
        split; first done. split; [done|by apply measure_frame].
      + destruct Hnext as [-> [-> ->]]. exists (Raised e), mid, a, 0.
        split; first done. split; [done|constructor].
  Qed.

  Variable n : Z.
  Variable f : F.
  Variable x : Id.
  Variable w : W.
  Local Notation read := (read_payload m n x).
  Local Notation change := (λ _ : Id, invoke_callback m f x).
  Local Notation trace := (update_trace read change w).
  Local Notation body := (read_update_return n f).
  Local Notation callee := (return_model m).

  Lemma indexed_update_trace count item mid :
    frame_steps callee (Running [x] body) ((w,None),None) count
      (Finished (result_status item)) ((mid,result_channel item),pending_error item) <->
    trace count item mid.
  Proof.
    rewrite -(update_run_exact m n f x w).
    have Hlower : lower_process
      (NamedFrame [("xs"%string,x)] [] (named_update "xs"%string "picked"%string n f)) =
      Some (Running [x] body) by done.
    split.
    - by apply (lift_lowered_steps callee [("xs"%string,x)] []
        (named_update "xs"%string "picked"%string n f) body).
    - intros Hrun.
      destruct (lower_forward_steps callee _ _ _ _ _ _ Hlower Hrun)
        as (p & c & τ & [= <- <-] & Hfinal & Hsteps).
      by injection Hfinal as <-.
  Qed.
  Definition measurement_run count out after :=
    linked_run m (Callee (Running [x] body) (ReturnLength 0)) (inl ((w,None),None))
      count out (after,pending_error out).

  Theorem measurement_trace count out after :
    measurement_run count out after <->
    ∃ steps r mid, trace steps r mid ∧
      match r with
      | Returned y => count = steps + 2 ∧ measure_returned y mid out after
      | Raised e => count = steps + 1 ∧ out = Raised e ∧ after = mid
      end.
  Proof.
    rewrite /measurement_run delivery_trace. by setoid_rewrite indexed_update_trace.
  Qed.

  Theorem measurement_exact out after :
    measure_after (update_result read change) w out after <->
    ∃ count, measurement_run count out after.
  Proof.
    split.
    - intros (r & mid & Hupdate & Hnext). apply update_erase in Hupdate as (steps & Htrace).
      destruct r as [y|e].
      + exists (steps + 2). apply measurement_trace. by exists steps, (Returned y), mid.
      + exists (steps + 1). apply measurement_trace. by exists steps, (Raised e), mid.
    - intros (count & Hrun). apply measurement_trace in Hrun as (steps & r & mid & Htrace & Hnext).
      exists r, mid. split; first by apply update_erase; exists steps.
      by destruct r; destruct Hnext.
  Qed.
End Observe.
