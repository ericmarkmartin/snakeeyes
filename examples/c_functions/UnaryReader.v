From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns PhaseWP SequentialWP
  ForcedSteps ForcedWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeReturn NativeHistory NativeSpace.
From SnakeEyes.Examples.CFunctions Require Import NullaryForward NullableReader NullableForward
  HelperSlots UnarySlot UnaryForward.

Section Getter.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable client api : addr.
  Variable inspect : W -> Id -> option Id.
  Variable x : Id.
  Local Notation receiver := (address_of ptr x).
  Local Notation args := [val_of_loc receiver].
  Local Notation answer := (λ w,inspect w x).
  Local Notation runtime := (machine_state (W * state) Id).
  Definition unary_reader := helper_job ptr client api (optional_value ptr) answer id args.

  Variable fn : function.
  Hypothesis Hbody : forwards_unary fn api.
  Variable σ : state.
  Hypothesis Hfn : σ.(st_fntbl) !! client = Some fn.
  Hypothesis Hapi : σ.(st_fntbl) !! api = None.
  Local Notation change := (unary_change fn receiver σ).

  Lemma unary_proof : slot_proof ptr api (optional_value ptr) answer id args fn σ 6.
  Proof.
    have Hl := proj1 Hbody. constructor.
    - unfold unary_layout in Hl. rewrite Hl. repeat constructor.
    - exact (proj1 (proj2 Hbody)).
    - intros ls hs H. destruct (unary_arguments _ _ _ _ _ Hl H) as (a & ->).
      destruct (unary_access _ _ _ _ _ Hl H) as (_ & _ & τ & Hfree & _). by exists τ.
    - intros ls hs w err τ H Hfree. destruct (unary_arguments _ _ _ _ _ Hl H) as (a & ->).
      by apply (unary_reduces ptr api answer x fn σ a hs w err τ).
  Qed.

  Theorem unary_finishes w err value u :
    job_finishes unary_reader ((w,σ),err) value u <->
      value = answer w ∧ ∃ τ, change τ ∧ u = ((w,τ),err).
  Proof.
    rewrite /unary_reader (helper_finishes _ _ _ _ _ _ _ _ _ _ unary_proof Hfn).
    setoid_rewrite (unary_change_exact _ _ _ _ (proj1 Hbody)). done.
  Qed.

  Theorem unary_realizes w err i a :
    room σ i a ->
    ∃ τ, job_finishes unary_reader ((w,σ),err) (answer w) ((w,τ),err) ∧ preserved σ τ.
  Proof.
    intros Hroom.
    destruct (unary_reserve fn receiver σ i a (proj1 Hbody) Hroom) as (hs & Hslot).
    destruct (unary_access _ _ _ _ _ (proj1 Hbody) Hslot) as (_ & _ & τ & Hfree & _).
    have Hchange : change τ by exists (slot i a),hs.
    exists τ. split; last exact (unary_preserved _ _ _ _ (proj1 Hbody) Hchange).
    apply unary_finishes. split; first done. by exists τ.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ runtime}.
  Variable δ : gname.
  Local Notation token := (ghost_var δ (1/2) (A:=runtime)).
  Theorem unary_reader_wp w err Φ :
    token ((w,σ),err) -∗
    (∀ τ, ⌜change τ⌝ -∗ token ((w,τ),err) -∗ Φ (answer w)) -∗ job_wp δ unary_reader Φ.
  Proof.
    iIntros "Ht H".
    iApply (helper_wp _ _ _ _ _ _ _ _ _ _ unary_proof Hfn with "Ht").
    iIntros (τ Hchange) "Ht". iApply ("H" with "[] Ht").
    iPureIntro. exact (proj1 (unary_change_exact _ _ _ _ (proj1 Hbody)) Hchange).
  Qed.
End Getter.
