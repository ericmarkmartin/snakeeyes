From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Lockstep ReturnObject FrameLink.

Section Sequence.
  Context {T V State : Type}.
  Variable m : sequential T V State.
  Local Notation machine := (sequential_language m).
  Local Notation steps := (nsteps (Λ := machine)).

  Lemma sequential_more n p σ q τ :
    steps (S n) ([p],σ) [] ([q],τ) <->
    ∃ u υ, advance m p σ u υ ∧ steps n ([u],υ) [] ([q],τ).
  Proof.
    split.
    - inversion 1 as [|count initial middle stop obs tail Hstep Hrest]; subst.
      destruct (sequential_step m _ _ _ _ Hstep) as (u & υ & -> & -> & Hnext).
      destruct tail; last done. by exists u, υ.
    - intros (u & υ & Hnext & Hrest).
      eapply (nsteps_l (Λ := machine) _ _ ([u],υ) _ [] []); last exact Hrest.
      by eapply (step_atomic (Λ := machine) _ _ _ _ [] [] []).
  Qed.
End Sequence.

Definition frame_steps {W Id Slot F} (m : runtime_model W Id Slot F) p σ k q τ :=
  nsteps (Λ := palladium m) k ([p],σ) [] ([q],τ).

Section Frames.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation callee := (return_model m).
  Local Notation language_of model :=
    (Sequential Finished finished (transition model) (language_laws model)).
  Local Definition both := Sequential linked_value linked_finished
    (linked_step m) (linked_language_laws m).
  Local Notation steps := (nsteps (Λ := linked_machine m)).

  Definition linked_run p σ k out τ :=
    steps k ([p],σ) [] ([linked_value out],inr τ).

  Lemma finished_frame v σ k out τ :
    frame_steps m (Finished v) σ k (Finished out) τ <->
    k = 0 ∧ v = out ∧ σ = τ.
  Proof.
    pose side := Sequential Finished finished (transition m) (language_laws m).
    destruct k; first by split; [inversion 1|intros (_ & -> & ->); constructor].
    rewrite /frame_steps (sequential_more side). split; last by intros [H _].
    intros (q & υ & Hstep & _). unfold side in Hstep. cbn [advance] in Hstep. inversion Hstep.
  Qed.

  Lemma run_caller p σ k out τ :
    linked_run (Caller p) (inr σ) k out τ <-> frame_steps m p σ k (Finished out) τ.
  Proof.
    revert p σ. induction k as [|k IH]; intros p σ.
    - split; inversion 1; subst; constructor.
    - rewrite /linked_run /frame_steps (sequential_more both)
        (sequential_more (language_of m)).
      split.
      + intros (q & υ & Hstep & Hrest).
        cbv [advance both] in Hstep. inversion Hstep; subst.
        do 2 eexists. split; first eassumption. by apply IH.
      + intros (q & υ & Hstep & Hrest). exists (Caller q), (inr υ).
        split; first by constructor. by apply IH.
  Qed.

  (* Count delivery once. An exceptional callee bypasses the entire
     caller, so its scalar suffix is the empty execution. *)
  Theorem run_callee p σ next k out τ :
    linked_run (Callee p next) (inl σ) k out τ <->
    ∃ r w a b, k = a + S b ∧
      frame_steps callee p σ a (Finished (result_status r))
        ((w,result_channel r),pending_error r) ∧
      frame_steps m (start_caller r next) (w,pending_error r) b (Finished out) τ.
  Proof.
    split.
    - revert p σ. induction k as [|k IH]; intros p σ.
      + inversion 1.
      + rewrite /linked_run (sequential_more both).
        intros (q & υ & Hstep & Hrest).
        cbv [advance both] in Hstep.
        inversion Hstep as [a sa b sb body Hadvance|w r body|]; subst.
        * apply IH in Hrest as (r & w & i & j & -> & Hfirst & Hlast).
          exists r, w, (S i), j. split; first done. split; last done.
          rewrite /frame_steps (sequential_more (language_of callee)). by do 2 eexists.
        * exists r, w, 0, k. split; first done. split; first constructor.
          by apply run_caller.
    - intros (r & w & a & b & -> & Hfirst & Hlast).
      revert p σ Hfirst. induction a as [|a IH]; intros p σ Hfirst.
      + inversion Hfirst; subst. rewrite /linked_run (sequential_more both).
        exists (Caller (start_caller r next)), (inr (w,pending_error r)).
        split; first constructor. by apply run_caller.
      + apply (sequential_more (language_of callee)) in Hfirst as (u & υ & Hstep & Hrest).
        rewrite /linked_run Nat.add_succ_l (sequential_more both).
        exists (Callee u next), (inl υ). split; first by constructor. by apply IH.
  Qed.
End Frames.
