From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields CacheProgram
  ContextEdge ContextActions CauseActions.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Reference HandleTable ExceptionSlot.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof.

(* Use one graph and one owner record for both accesses. The fixed
   context edge and the writable cause edge can point to the same
   object. The getter adds one root for the setter to consume. *)
Section Transfer.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable physical : W -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab src).
  Local Notation ref := (owned γ tab physical_ref).
  Local Notation receiver := (ref ptr src).
  Local Notation state := (ExceptionSlot.state γ η site m (Link Cause) physical).
  Local Notation context w := (linked m ContextLink w src).
  Local Notation update w := (replace m (Link Cause) src (context w) w).

  Definition read_context api w rs err :=
    (receiver -∗ state w rs err -∗
      WP call_ptr api ptr {{ v,receiver ∗ optional_ref ref (context w) v ∗
        state w (register rs (context w)) err }})%I.

  Theorem wp_transfer client get set w rs err :
    fntbl_entry client (impl_client_context_to_cause get set) -∗
    read_context get w rs err -∗
    (∀ v,writing γ η site m (Link Cause) tab physical physical_ref set w rs err (context w) v) -∗
    receiver -∗ state w rs err -∗ WP call_ptr client ptr {{ _,receiver ∗
      ∃ t,⌜update w err t⌝ ∗ state t rs err }}.
  Proof.
    iIntros "Hfn Hget Hset Hr Hw".
    iApply (Proof.wp_context_to_cause_body with "Hfn").
    iPoseProof ("Hget" with "Hr Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hr & Hv & Hw)".
    by iApply ("Hset" $! v with "Hr Hv Hw").
  Qed.
End Transfer.

Section Actions.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (frame Id * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable hook : Id.
  Variable data : metadata Id.
  Variable context : option Id.
  Variable tab : table Id.
  Variable physical : frame Id -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab src).
  Local Notation receiver := (owned γ tab physical_ref ptr src).
  Local Notation fields := (CauseActions.model site hook data context).
  Local Notation state := (ExceptionSlot.state γ η site fields (Link Cause) physical).

  (* No premise that the old cause is empty. The hook can clear the
     installed cause while the context remains independently held. *)
  Theorem wp_suppressed client get set w rs err :
    fntbl_entry client (impl_client_context_to_cause get set) -∗
    read_context γ η site fields tab physical physical_ref get w rs err -∗
    setter γ η site fields (Link Cause) tab physical physical_ref set -∗
    receiver -∗ state w rs err -∗ WP call_ptr client ptr {{ _,receiver ∗
      ∃ t,⌜replace fields (Link Cause) src context w err t ∧
        suppressed fields t src = true ∧ linked fields ContextLink t src = context⌝ ∗
        state t rs err }}.
  Proof.
    iIntros "Hfn Hget #Hset Hr Hw".
    iPoseProof (wp_transfer γ η site fields tab physical physical_ref client get set w rs err
      with "Hfn Hget [] Hr Hw") as "H".
    { iIntros (v). iApply ("Hset" with "[]"). iPureIntro. apply CauseActions.identifies. }
    iApply (wp_wand with "H"). iIntros (_) "[$ H]".
    iDestruct "H" as (t Hstep) "Hw". iExists t. iFrame. iPureIntro.
    split; first done. by apply (CauseActions.return_flag site hook data context w err context t).
  Qed.
End Actions.
