From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Length.
From SnakeEyes.Palladium Require Import Language Scope Lockstep FrameExecution
  FixedFrame SequentialSafety.

(* This is a scalar peephole optimization. The short form still
   invokes the runtime operation once, including all callback effects.
   No Python integer object is allocated by either instruction. *)
Definition save_and_return {F} i : code F := BindLength i (ReturnScalar 0).

Lemma length_scope {F} locals regs i :
  check_scope locals regs (ReturnLength (F := F) i) =
    check_scope locals regs (save_and_return (F := F) i).
Proof. by simpl; rewrite Bool.andb_true_r. Qed.

Definition length_suffix_steps {Id} (out : outcome Id) :=
  match out with Returned _ => 1%nat | Raised _ => 0%nat end.

Section Equivalence.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable xs : list Id.
  Variable zs : list Z.
  Variable i : nat.
  Local Definition side := Sequential Finished finished (transition m) (language_laws m).
  Local Notation direct := (InFrame xs zs (ReturnLength i)).
  Local Notation saved := (InFrame xs zs (save_and_return i)).
  Local Notation suffix r := (bind_result xs zs (ReturnScalar 0) r).
  Local Notation safe := (adequate (Λ := palladium m) NotStuck).
  Implicit Types (σ τ : machine_state W Id) (out : outcome Id)
    (r : api_result (length_value (maximum m)) Id) (w : W)
    (φ : outcome Id -> machine_state W Id -> Prop).

  Lemma saved_suffix_exact r w :
    fixed_frame m (suffix r) (w,pending r) (length_suffix_steps (length_result r))
      (length_result r) (w,pending r).
  Proof.
    destruct r as [n|e]; last apply fixed_final.
    eapply fixed_step; [eapply ScalarStep; done| |apply fixed_final].
    intros q τ Hstep. inversion Hstep; subst. split; last done.
    lazymatch goal with
    | H : (_ :: _) !! 0 = Some _ |- _ => by injection H as <-
    end.
  Qed.

  (* Compare any full final state, including the pending error. The
     equation is valid even for an absent operand or partial size
     method. The equivalence below additionally covers stuckness. *)
  Theorem return_length_steps σ k out τ :
    frame_steps m saved σ k (Finished out) τ <->
      k = S (length_suffix_steps out) ∧
      frame_steps m direct σ 1 (Finished out) τ.
  Proof.
    destruct k as [|k]; first by split; [inversion 1|intros [H _]].
    rewrite /frame_steps !(sequential_more side). split.
    - intros (q & υ & Hstep & Hrest).
      cbv [side advance save_and_return] in Hstep. inversion Hstep; subst.
      apply saved_suffix_exact in Hrest as (-> & -> & ->).
      split; first done. do 2 eexists. split; last constructor.
      cbv [side advance]. by econstructor; eassumption.
    - intros (Heq & q & υ & Hstep & Hrest). inversion Hrest; subst.
      cbv [side advance] in Hstep. inversion Hstep; subst.
      injection Heq as ->. do 2 eexists. split.
      + cbv [side advance save_and_return]. by econstructor; eassumption.
      + apply saved_suffix_exact. done.
  Qed.

  Corollary length_terminates σ out τ :
    (∃ k, frame_steps m saved σ k (Finished out) τ) <->
    (∃ k, frame_steps m direct σ k (Finished out) τ).
  Proof.
    split.
    - intros (k & H). apply return_length_steps in H as [_ H]. by exists 1.
    - intros ([|k] & H); first by inversion H.
      apply (sequential_more side) in H as (q & υ & Hstep & Hrest).
      cbv [side advance] in Hstep. inversion Hstep; subst.
      apply finished_frame in Hrest as (-> & <- & <-).
      exists (S (length_suffix_steps (length_result r))). apply return_length_steps. split; first done.
      apply (sequential_more side). do 2 eexists. split; [exact Hstep|constructor].
  Qed.

  Lemma saved_suffix_safe r w φ :
    safe (suffix r) (w,pending r) φ <-> φ (length_result r) (w,pending r).
  Proof.
    destruct r as [n|e]; last apply (sequential_value_safe side).
    rewrite (sequential_advance_safe side (suffix (Returned n)) _ _ eq_refl). split.
    - intros [_ Hnext]. apply (proj1 (sequential_value_safe side _ _ _)).
      apply (Hnext _ _). cbv [side advance]. by eapply ScalarStep.
    - intros Hpost. split.
      + do 2 eexists. cbv [side advance]. by eapply ScalarStep.
      + intros q τ Hstep. cbv [side advance] in Hstep. inversion Hstep; subst.
        lazymatch goal with
        | H : (_ :: _) !! 0 = Some _ |- _ => injection H as <-
        end.
        by apply (sequential_value_safe side).
  Qed.

  Theorem return_length_safe σ φ :
    safe direct σ φ <-> safe saved σ φ.
  Proof.
    rewrite (sequential_advance_safe side direct _ _ eq_refl)
      (sequential_advance_safe side saved _ _ eq_refl).
    split; intros [(q & υ & Hstep) Hnext]; split.
    all: try (cbv [side advance save_and_return] in Hstep; inversion Hstep; subst;
      do 2 eexists; cbv [side advance save_and_return]; by econstructor; eassumption).
    - intros t τ H. cbv [side advance save_and_return] in H. inversion H; subst.
      apply saved_suffix_safe. apply (proj1 (sequential_value_safe side _ _ _)).
      apply (Hnext _ _). cbv [side advance]. by econstructor; eassumption.
    - intros t τ H. cbv [side advance] in H. inversion H; subst.
      apply (sequential_value_safe side). apply (proj1 (saved_suffix_safe _ _ _)).
      apply (Hnext _ _). cbv [side advance save_and_return]. by econstructor; eassumption.
  Qed.
End Equivalence.
