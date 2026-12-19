From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception ExceptionFields ContextEdge
  ContextActions CauseActions.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary HandleTable ExceptionSlot.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionSlotState
  ExceptionSlotDrop ExceptionSlotGuard ExceptionSlotEffect ExceptionCauseState ExceptionCauseWrite.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof SnakeEyes.Examples.Fields.Cause.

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
  Variable outside : Id -> nat.
  Local Notation m := (CauseActions.model site hook data context).
  Local Notation f := (Link Cause).
  Local Notation src := (owner site).
  Local Notation self := (address tab src).
  Local Notation row := (cause_row site m tab).
  Local Notation physical := (slot_physical site m f tab outside row).
  Local Notation state := (ExceptionSlot.state γ η site m f physical).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I) self src).
  Local Notation protected := (slot_protected site m f outside).
  Local Notation copied w err := (dispose (current w) err (write w context)).

  Lemma cause_drop_history old err t rs pending :
    state t rs pending ==∗ state (dispose old err t) rs pending.
  Proof.
    iIntros "Ht". iApply (slot_relabel with "[] Ht").
    - exact (disposed old err t).
    - rewrite /cause_row /fixed_context.
      change (suppressed m t src) with (suppress data t).
      change (suppressed m (dispose old err t) src) with (suppress data (dispose old err t)).
      rewrite discard_flag.
      change (linked m Cause (dispose old err t) src) with (current (dispose old err t)).
      rewrite disposed. by iIntros "$".
  Qed.

  (* The surviving old cause is dropped once. The getter reference
     becomes the second field edge. No opaque release or callback
     premise is needed in this case. *)
  Theorem wp_cause_copy client get set e cast xdec dealloc w rs err :
    protected (current w) (write w context) rs err ->
    fntbl_entry client (impl_client_context_to_cause get set) -∗
    exception_reads (Link ContextLink) get e -∗ cause_writes set cast xdec dealloc -∗
    own -∗ state w rs err -∗
    WP call_ptr client self {{ _, own ∗ state (copied w err) rs err }}.
  Proof.
    iIntros (Hguard) "Hfn Hread Hwrite Hself Hw".
    iApply (Proof.wp_context_to_cause_body with "Hfn").
    iPoseProof (wp_cause_context _ _ _ _ _ _ _ _ _ _ _ with "Hread Hself Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hself & Hv & Hw)".
    iApply wp_fupd.
    iPoseProof (wp_cause_commit γ η site m tab outside set cast xdec dealloc
      w (write w context) rs err context v (state (write w context) rs err)
      (CauseActions.commits site hook data context w context)
      with "Hwrite Hv Hw []") as "Hset".
    { iSplit; last by iIntros "$". by iApply slot_no_final. }
    iApply (wp_wand with "Hset"). iIntros (_) "Ht".
    iMod (cause_drop_history (current w) err with "Ht") as "Hu". by iFrame.
  Qed.

  (* Repeating the client with the same context keeps the existing
     cause live even if no external root protects that object. *)
  Corollary wp_cause_repeat client get set e cast xdec dealloc w rs err :
    current w = None ->
    fntbl_entry client (impl_client_context_to_cause get set) -∗
    exception_reads (Link ContextLink) get e -∗ cause_writes set cast xdec dealloc -∗
    own -∗ state w rs err -∗
    WP call_ptr client self {{ _, WP call_ptr client self {{ _, own ∗
      state (dispose context err (write (write w context) context)) rs err }} }}.
  Proof.
    iIntros (Hempty) "#Hfn #Hread #Hwrite Hself Hw".
    iPoseProof (wp_cause_copy client get set e cast xdec dealloc w rs err
      with "Hfn Hread Hwrite Hself Hw") as "Hrun".
    { rewrite Hempty. by intros x. }
    iApply (wp_wand with "Hrun"). iIntros (_) "[Hself Ht]".
    iEval (rewrite Hempty) in "Ht".
    iApply (wp_cause_copy client get set e cast xdec dealloc (write w context) rs err
      with "Hfn Hread Hwrite Hself Ht").
    apply (slot_reinstalled site m f outside (write (write w context) context)).
  Qed.
End Actions.
