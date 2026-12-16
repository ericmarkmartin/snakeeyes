From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Palladium Require Import Language Phases PhaseWP PhaseRuns
  CatchHeap ClearContext ClearAfter.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeHistory NativeCapacity.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import HelperSlots BinaryForward ContextBinding.

Definition setter_link (client api : addr) (σ : state) :=
  σ.(st_fntbl) !! client = Some (impl_client_set_context (fn_loc api)) ∧
  σ.(st_fntbl) !! api = None.

Lemma setter_stays client api σ τ :
  setter_link client api σ -> preserved σ τ -> setter_link client api τ.
Proof. intros H [Ht _]. by unfold setter_link; rewrite Ht. Qed.

(* An entry point restricted to clearing, so the second argument
   must be the C null pointer. Its import deletes one context edge
   in a profile with no finalizer on that release. *)
Section Clear.
  Context {Aux : Type}.
  Variable ptr : pointers nat.
  Variable client api : addr.
  Local Notation pair := (link_world * Aux)%type.
  Local Notation state_pair := (pair * state)%type.
  Local Notation project := (λ v : state_pair,v.1.1).
  Local Notation fn := (impl_client_set_context (fn_loc api)).
  Local Notation receiver x := (address_of ptr x).
  Local Notation args x := (pair_values (receiver x) NULL_loc).
  Definition forget_field x (v : pair) := (clear_context v.1 x,v.2).
  Definition clear_client x :=
    helper_job ptr client api (λ _ : unit,VOID) (λ _ : pair,tt) (forget_field x) (args x).

  Lemma clear_client_runs x w a σ err τ :
    setter_link client api σ ->
    job_finishes (clear_client x) (((w,a),σ),err) tt τ <->
      ∃ u, helper_change fn (args x) σ u ∧ τ = (((clear_context w x,a),u),err).
  Proof.
    intros [Hfn Hapi].
    have Hbody := setter_proof ptr api (forget_field x) (receiver x) NULL_loc
      fn σ (set_context_forwards api) Hapi.
    rewrite /clear_client (helper_finishes _ _ _ _ _ _ _ _ _ _ Hbody Hfn).
    split; [by intros [_ H]|by intros; split].
  Qed.

  Lemma clear_client_history x w a σ err τ :
    setter_link client api σ ->
    job_finishes (clear_client x) (((w,a),σ),err) tt τ ->
    ∃ u, preserved σ u ∧ τ = (((clear_context w x,a),u),err).
  Proof.
    intros Hlink H. apply (clear_client_runs _ _ _ _ _ _ Hlink) in H as (u & Hchange & ->).
    exists u. split; last done.
    exact (pair_preserved _ _ _ _ _ (proj1 (set_context_forwards api)) Hchange).
  Qed.

  Lemma clear_client_realizes x w a σ err :
    setter_link client api σ -> capacity σ 1 ->
    ∃ u, job_finishes (clear_client x) (((w,a),σ),err) tt
      (((clear_context w x,a),u),err) ∧ preserved σ u.
  Proof.
    intros Hlink Hcapacity. have Hl := proj1 (set_context_forwards api).
    destruct (pair_room _ (receiver x) NULL_loc _ Hl Hcapacity) as (u & Hchange).
    exists u. split; last exact (pair_preserved _ _ _ _ _ Hl Hchange).
    apply (clear_client_runs _ _ _ _ _ _ Hlink). by exists u.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state state_pair nat)}.
  Variable δ : gname.
  Theorem clear_client_wp σ a :
    setter_link client api σ ->
    clears_context δ project (history_at σ a) clear_client (Σ:=Σ).
  Proof.
    intros Hready e [[w aux] υ] err Φ [Ha Hp] _.
    destruct (setter_stays _ _ _ _ Hready Hp) as [Hfn Hapi].
    have Hbody := setter_proof ptr api (forget_field e) (receiver e) NULL_loc
      fn υ (set_context_forwards api) Hapi.
    iIntros "Ht Hk".
    iApply (helper_wp _ _ _ _ _ _ _ _ _ _ Hbody Hfn δ (w,aux) err with "Ht").
    iIntros (τ Hchange) "Ht".
    iApply ("Hk" $! ((clear_context w e,aux),τ) with "[] Ht").
    iPureIntro. split; first done. split; first done. eapply preserved_trans; first exact Hp.
    exact (pair_preserved _ _ _ _ _ (proj1 (set_context_forwards api)) Hchange).
  Qed.
End Clear.
