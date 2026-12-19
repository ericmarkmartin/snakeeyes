From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Finalizers CollectorPass ContextCases
  CyclicArguments RescuePass.
From SnakeEyes.CAPI Require Import Ssize GC Exception PendingAction.
From SnakeEyes.Examples.GC Require Import Code Proof CollectExact.

(* The fallthrough path calls neither SetContext nor SetRaisedException.
   Its postcondition records the first collection's effects even though
   the client returns -1. *)
Section Empty.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : gc_state W -> option E -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.
  Variable pass : GC.cycle W.

  Lemma wp_empty client take put clear gc w :
    fntbl_entry client (impl_client_collect_clear_pending take put clear gc) -∗
    collect_api runtime pass gc -∗ get_raised_spec runtime owned take -∗
    runtime w None -∗
    WP Call (Val client) [] {{ v,
      ⌜index_value v (-1)⌝ ∗ ∃ n after, ⌜GC.collect pass w n after⌝ ∗ runtime after None }}.
  Proof.
    iIntros "Hfn #Hgc Hget Hs".
    iApply (wp_collect_clear_pending_body with "Hfn").
    iApply (wp_wand with "(Hgc Hs)"). iIntros (r) "H".
    iDestruct "H" as (n Hv after Hpass) "Hs".
    iApply (wp_no_pending with "Hget Hs"). iIntros "Hs".
    iSplit; first done. iExists n, after. by iFrame.
  Qed.
End Empty.

Section Linked.
  Context `{!refinedcG Σ}.
  Variable runtime : gc_state (finalizer_world nat) -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Local Notation ready i := (GCState true false (world i)).
  Local Notation state i := (runtime (ready i)).

  Definition clear_saved (clear : loc) :=
    while_clear runtime owned (λ p, Call (Val clear) [Val p; Val NULL_loc])
      src (ready Revived) (ready Detached).

  (* Only a live pending reference to the owner of this context
     allows the receiver call and this particular second pass. *)
  Theorem wp_pending client take put clear gc :
    fntbl_entry client (impl_client_collect_clear_pending take put clear gc) -∗
    collect_api runtime (traced_cycle ops) gc -∗
    get_raised_spec runtime owned take -∗ install_first runtime owned put -∗
    clear_saved clear -∗ state Awaiting (Some src) -∗
    WP Call (Val client) [] {{ v,
      ⌜index_value v 1⌝ ∗ state Retired (Some src) }}.
  Proof.
    iIntros "Hfn #Hgc Hget Hput Hclear Hs".
    iApply (wp_collect_clear_pending_body with "Hfn").
    iPoseProof (wp_phase runtime gc Awaiting (Some src) with "Hgc Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[_ Hs]".
    iApply (wp_use_pending with "Hget Hput Hclear Hs"). iIntros "Hs".
    by iApply (wp_phase runtime gc Detached (Some src) with "Hgc Hs").
  Qed.

  Theorem wp_missing client take put clear gc :
    fntbl_entry client (impl_client_collect_clear_pending take put clear gc) -∗
    collect_api runtime (traced_cycle ops) gc -∗
    get_raised_spec runtime owned take -∗ state Awaiting None -∗
    WP Call (Val client) [] {{ v, ⌜index_value v (-1)⌝ ∗ state Revived None }}.
  Proof.
    iIntros "Hfn Hgc Hget Hs".
    iPoseProof (wp_empty with "Hfn Hgc Hget Hs") as "H".
    iApply (wp_wand with "H"). iIntros (r) "[$ H]".
    iDestruct "H" as (n after Hafter) "Hs".
    by apply (RescuePass.active Awaiting) in Hafter as [_ ->].
  Qed.
End Linked.
