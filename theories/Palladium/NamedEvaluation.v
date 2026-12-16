From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Length Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Named NamedRuns.

(* A run witness and a safety proof for all executions. The latter
   gives uniqueness of the result and final state. *)
Section Evaluation.
  Context `{EqDecision Name} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation machine := (named_machine (Name := Name) m).
  Local Notation steps := (language.nsteps (Λ := machine)).
  Implicit Types (p q : named_process Name Id F) (σ τ υ : machine_state W Id)
    (out : outcome Id) (n : nat) (xs : list (Name * Id)) (zs : list (Name * Z)).

  Definition computes p σ n out τ :=
    steps n ([p],σ) [] ([NamedFinished out],τ) ∧
    adequate (Λ := machine) NotStuck p σ (λ result final, result = out ∧ final = τ).

  Lemma computes_result p σ n out τ k other υ :
    computes p σ n out τ ->
    steps k ([p],σ) [] ([NamedFinished other],υ) ->
    other = out ∧ υ = τ.
  Proof.
    intros [_ Hsafe] Htrace. refine (adequate_result _ _ _ _ Hsafe [] υ other _).
    apply erased_steps_nsteps. by exists k, [].
  Qed.

  Lemma computes_step xs zs body σ q τ n out υ :
    named_step m (NamedFrame xs zs body) σ q τ ->
    (∀ p state, named_step m (NamedFrame xs zs body) σ p state -> p = q ∧ state = τ) ->
    computes q τ n out υ -> computes (NamedFrame xs zs body) σ (S n) out υ.
  Proof.
    intros Hstep Hunique [Hrun Hsafe]. split; first by eapply named_prepend.
    apply frame_adequate; first by exists q, τ.
    intros p state Hother. by destruct (Hunique p state Hother) as [-> ->].
  Qed.

  Lemma computes_final out σ : computes (NamedFinished out) σ 0 out σ.
  Proof. split; [exact (language.nsteps_refl _)|by apply final_adequate]. Qed.

  Lemma computes_constant xs zs z w :
    computes (NamedFrame xs zs (NReturnConstant z)) (w,None) 1 (Returned z) (w,None).
  Proof.
    eapply computes_step; [apply NConstantStep| |apply computes_final].
    intros p state Hstep. by inversion Hstep.
  Qed.

  Lemma computes_copy xs zs target source x next w n out τ :
    fetch source xs = Some x ->
    computes (NamedFrame ((target,x)::xs) zs next) (w,None) n out τ ->
    computes (NamedFrame xs zs (NCopy target source next)) (w,None) (S n) out τ.
  Proof.
    intros Hx Hrun. eapply computes_step; [eapply NCopyStep; exact Hx| |exact Hrun].
    intros p state Hstep. inversion Hstep; subst. split; congruence.
  Qed.

  (* Selecting a callback result determines both the continuation and
     the indicator. A raised result bypasses the rest of the frame. *)
  Lemma computes_invocation xs zs f name x next w r after n out τ :
    fetch name xs = Some x ->
    invoke_callback m f x w r after ->
    (∀ other final, invoke_callback m f x w other final -> other = r ∧ final = after) ->
    computes (match r with
         | Returned _ => NamedFrame xs zs next
         | Raised e => NamedFinished (Raised e)
         end) (after,Effects.pending r) n out τ ->
    computes (NamedFrame xs zs (NCall f name next)) (w,None) (S n) out τ.
  Proof.
    intros Hx Hcall Hunique Hrun.
    eapply computes_step; [eapply NCallStep; [exact Hx|exact Hcall]| |exact Hrun].
    intros p state Hstep. inversion Hstep; subst.
    lazymatch goal with
    | Hact : invoke_callback _ _ ?y _ _ _ |- _ =>
      assert (Heq : y = x); [congruence|rewrite Heq in Hact];
      by destruct (Hunique _ _ Hact) as [-> ->]
    end.
  Qed.

  Lemma computes_call xs zs f name x next w after n out τ :
    fetch name xs = Some x ->
    invoke_callback m f x w (Returned tt) after ->
    (∀ r final, invoke_callback m f x w r final -> r = Returned tt ∧ final = after) ->
    computes (NamedFrame xs zs next) (after,None) n out τ ->
    computes (NamedFrame xs zs (NCall f name next)) (w,None) (S n) out τ.
  Proof. apply (computes_invocation xs zs f name x next w (Returned tt) after). Qed.

  Lemma computes_raising_call xs zs f name x next w e after :
    fetch name xs = Some x ->
    invoke_callback m f x w (Raised e) after ->
    (∀ other final, invoke_callback m f x w other final -> other = Raised e ∧ final = after) ->
    computes (NamedFrame xs zs (NCall f name next)) (w,None) 1 (Raised e) (after,Some e).
  Proof.
    intros Hx Hcall Hunique. eapply computes_invocation; [exact Hx|exact Hcall|exact Hunique|].
    apply computes_final.
  Qed.

  Lemma computes_length xs zs name x w r after :
    fetch name xs = Some x -> size_action m x w r after ->
    (∀ other final, size_action m x w other final -> other = r ∧ final = after) ->
    computes (NamedFrame xs zs (NReturnLength name)) (w,None) 1
      (length_result r) (after,pending_error r).
  Proof.
    intros Hx Hcall Hunique.
    eapply computes_step; [eapply NLengthStep; [exact Hx|exact Hcall]| |].
    - intros p state Hstep. inversion Hstep; subst.
      lazymatch goal with
      | Hact : size_action _ ?y _ _ _ |- _ =>
        assert (Heq : y = x); [congruence|rewrite Heq in Hact];
        by destruct (Hunique _ _ Hact) as [-> ->]
      end.
    - destruct r; apply computes_final.
  Qed.
End Evaluation.
