From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns PhaseWP SequentialWP
  ForcedSteps ForcedWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeStart NativeReturn.
From SnakeEyes.Examples.CFunctions Require Import HelperMachine NullaryForward.

(* Each successful call allocates automatic argument slots and
   releases those exact slots on exit. Caesium can alternatively
   take the allocation-failure loop. *)
Definition helper_change fn vs σ τ :=
  ∃ ls hs, arguments fn vs σ ls hs ∧ released (entered_frame fn ls) (entry_state σ hs) τ.

Lemma helper_enter fn client vs σ q τ :
  Forall2 has_layout_val vs fn.(f_args).*2 ->
  fn.(f_local_vars) = [] -> σ.(st_fntbl) !! client = Some fn ->
  c_step (invoke_c client vs) σ q τ <->
    (q = AllocFailed ∧ τ = σ) ∨ ∃ ls hs, arguments fn vs σ ls hs ∧
      q = entry_code fn ls ∧ τ = entry_state σ hs.
Proof.
  intros Hargs Hnone Hfn. split.
  - intros Hstep.
    destruct (focus_step [] _ _ _ _ (head_invoke client _) Hstep) as (r & -> & Hr).
    by eapply enter_inv.
  - intros [[-> ->]|(ls & hs & Hslot & -> & ->)].
    + apply (under_context [] _ _ _ _). by eapply failure_step.
    + apply (under_context [] _ _ _ _). by eapply enter_step.
Qed.

Section Helper.
  Context {W Id R : Type}.
  Variable ptr : pointers Id.
  Variable client api : addr.
  Variable encode : R -> val.
  Variable inspect : W -> R.
  Variable update : W -> W.
  Variable vs : list val.
  Local Notation m := (helper_machine ptr api encode inspect update vs).
  Local Notation start := (InHelper (invoke_c client vs)).
  Local Notation failed := (InHelper AllocFailed).
  Local Notation runtime := (machine_state (W * state) Id).
  Definition helper_job := Job m start.

  Variable fn : function.
  Variable σ : state.
  Local Notation change := (helper_change fn vs σ).

  Record slot_proof (steps : nat) : Prop := Slots {
    correct_layout : Forall2 has_layout_val vs fn.(f_args).*2;
    no_locals : fn.(f_local_vars) = [];
    release_slots : ∀ ls hs, arguments fn vs σ ls hs ->
      ∃ τ, released (entered_frame fn ls) (entry_state σ hs) τ;
    slot_instructions : ∀ ls hs w err τ,
      arguments fn vs σ ls hs -> released (entered_frame fn ls) (entry_state σ hs) τ ->
      forced m steps (InHelper (entry_code fn ls)) ((w,entry_state σ hs),err)
        (HelperResult (inspect w)) ((update w,τ),err)
  }.

  Variable steps : nat.
  Hypothesis Hproof : slot_proof steps.
  Hypothesis Hfn : σ.(st_fntbl) !! client = Some fn.

  Definition slot_entry (w : W) (err : option Id) code s u :=
    ∃ ls hs τ, arguments fn vs σ ls hs ∧
      released (entered_frame fn ls) (entry_state σ hs) τ ∧
      code = InHelper (R:=R) (entry_code fn ls) ∧
      s = ((w,entry_state σ hs),err) ∧ u = ((update w,τ),err).

  Lemma helper_prefix w err :
    choice_prefix m start ((w,σ),err) failed (slot_entry w err) steps (inspect w).
  Proof.
    destruct Hproof as [Hargs Hnone Hrelease Hrun]. constructor.
    - intros q after.
      have Hstart := helper_enter fn client vs σ AllocFailed σ Hargs Hnone Hfn.
      cbn [helper_machine advance].
      rewrite (helper_internal ptr api encode inspect update vs _ σ AllocFailed σ w err
        q after ltac:(apply Hstart; by left)).
      split.
      + intros (r & t & H & -> & ->).
        apply (helper_enter fn _ _ _ _ _ Hargs Hnone Hfn) in H
          as [[-> ->]|(ls & hs & Hslot & -> & ->)]; first by left.
        destruct (Hrelease _ _ Hslot) as (τ & Hfree).
        right. exists ((update w,τ),err). by exists ls,hs,τ.
      + intros [[-> ->]|(u & ls & hs & τ & Hslot & _ & -> & -> & _)].
        * exists AllocFailed,σ. split; last done. apply Hstart. by left.
        * exists (entry_code fn ls),(entry_state σ hs). split; last done.
          apply (helper_enter fn _ _ _ _ _ Hargs Hnone Hfn). right. by exists ls,hs.
    - apply helper_reduces, failed_entry.
    - intros q s u (ls & hs & τ & Hslot & Hfree & -> & -> & ->). by apply Hrun.
  Qed.

  Lemma helper_history w err code s u :
    slot_entry w err code s u -> ∃ τ, change τ ∧ u = ((update w,τ),err).
  Proof.
    intros (ls & hs & τ & Hin & Hfree & _ & _ & ->).
    exists τ. split; last done. by exists ls,hs.
  Qed.

  Theorem helper_finishes w err value u :
    job_finishes helper_job ((w,σ),err) value u <->
      value = inspect w ∧ ∃ τ, change τ ∧ u = ((update w,τ),err).
  Proof.
    split.
    - intros [k H]. apply (choice_exact _ _ _ _ _ _ _ _ _ _ (helper_prefix w err)) in H
        as (_ & -> & q & t & Hr). split; first done. by eapply helper_history.
    - intros [-> (τ & (ls & hs & Hin & Hfree) & ->)].
      exists (S steps). apply (choice_exact _ _ _ _ _ _ _ _ _ _ (helper_prefix w err)).
      split; first done. split; first done.
      exists (InHelper (entry_code fn ls)),((w,entry_state σ hs),err).
      by exists ls,hs,τ.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ runtime}.
  Variable δ : gname.
  Local Notation token := (ghost_var δ (1/2) (A:=runtime)).

  Theorem helper_wp w err Φ :
    token ((w,σ),err) -∗
    (∀ τ, ⌜change τ⌝ -∗ token ((update w,τ),err) -∗ Φ (inspect w)) -∗ job_wp δ helper_job Φ.
  Proof.
    iIntros "Ht H". iApply (wp_choice m δ _ _ _ _ _ _ _ (helper_prefix w err) with "Ht").
    iIntros (q s u Hu) "Ht". apply helper_history in Hu as (τ & Hchange & ->).
    by iApply ("H" with "[//] Ht").
  Qed.
End Helper.
