From iris.base_logic.lib Require Import ghost_map ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Finalizers ContextActions ContextCases
  CyclicArguments RescuePass.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import GC Ssize PendingAction.
From SnakeEyes.Examples.GC Require Import Code PendingApi.
From SnakeEyes.CPython Require Import ExceptionCode Thread Raised GCControlCode GCControlState
  GCControl GCCollectFrame GCCollect GCRescuePass GCPendingThread GCPendingEdge.

Section Fields.
  Context `{!refinedcG Σ}.
  Variable ptr : nat -> loc.

  (* Only the touched field and one mortal count word have to be
     exposed. Additional fields are private to the implementation. *)
  Definition expose (extra : bool -> phase -> iProp Σ) :=
    (extra false Revived -∗ row ptr Revived ∗
       (row ptr Detached -∗ extra false Detached))%I.

  Lemma expose_frame (keep : bool -> iProp Σ) :
    ⊢ expose (λ busy i, (row ptr i ∗ keep busy)%I).
  Proof. by iIntros "[$ H] $". Qed.
End Fields.

Section Linked.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable ptr : nat -> loc.
  Variable extra : bool -> phase -> iProp Σ.
  Variable e : control_env.
  Variable d : collect_env.
  Variable t interp : loc.
  Local Notation rt := (runtime γ η κ ptr extra e t interp).
  Local Notation current := (state γ η κ ptr extra e t interp).
  Local Notation own := (owned γ ptr).
  Local Notation heap := (rest γ η κ extra).

  Lemma wp_held_clear clear cast xdec dealloc :
    expose ptr extra -∗ clear_entries clear cast xdec dealloc -∗
    clear_saved rt own clear.
  Proof.
    iIntros "Hborrow Hentries" (p) "[-> Hroot] Hw".
    iEval (rewrite exact_state) in "Hw".
    iDestruct "Hw" as "(Hctx & Hswitch & [Hs Hextra] & Hpending)".
    iDestruct ("Hborrow" with "Hextra") as "[Hrow Hrestore]".
    iDestruct (test_owner with "Hrow") as "[$ Hrow]".
    iPoseProof (wp_clear_edge with "Hentries Hs Hrow") as "H".
    iApply (wp_wand with "H"). iIntros (_) "[Hs Hrow]".
    iDestruct ("Hrestore" with "Hrow") as "Hextra".
    rewrite exact_state. by iFrame.
  Qed.

  (* The two calls share a single driver service. It supplies the
     collector internals, including selection and callback dispatch.
     The rest executes the wrappers, context write and non-last drop. *)
  Theorem wp_pending_owner client take put clear gc cast xdec dec dealloc :
    fntbl_entry client (impl_client_collect_clear_pending take put clear gc) -∗
    fntbl_entry gc (collect_body e d) -∗
    fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)) -∗
    saved_indicator_entries d xdec dec -∗ raised_entries e d take put -∗
    clear_entries clear cast xdec dealloc -∗ expose ptr extra -∗
    driver e d t interp heap own (traced_cycle ops) -∗ current Awaiting (Some src) -∗
    WP Call (Val client) [] {{ v, ⌜index_value v 1⌝ ∗ current Retired (Some src) }}.
  Proof.
    iIntros "Hclient Hgc #Hthread #Hshared Hwrap Hclear Hborrow Hdriver Hw".
    iPoseProof (wp_PyGC_Collect e d t interp heap own (traced_cycle ops)
      gc xdec dec with "Hgc Hthread Hshared Hdriver") as "#Hapi".
    iDestruct (wp_cycle_raised e d t interp heap own with "Hthread Hshared Hwrap")
      as "[Hget Hput]".
    iPoseProof (wp_held_clear with "Hborrow Hclear") as "Hclear".
    iEval (rewrite -exact_state) in "Hw".
    iPoseProof (wp_pending rt own with "Hclient Hapi Hget Hput Hclear Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hw]". by rewrite -exact_state.
  Qed.

  Theorem wp_empty_indicator client take put clear gc xdec dec :
    fntbl_entry client (impl_client_collect_clear_pending take put clear gc) -∗
    fntbl_entry gc (collect_body e d) -∗
    fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)) -∗
    saved_indicator_entries d xdec dec -∗
    fntbl_entry take (impl_PyErr_GetRaisedException (save_error d) (current_thread e)) -∗
    driver e d t interp heap own (traced_cycle ops) -∗ current Awaiting None -∗
    WP Call (Val client) [] {{ v, ⌜index_value v (-1)⌝ ∗ current Revived None }}.
  Proof.
    iIntros "Hclient Hgc #Hthread #Hshared Htake Hdriver Hw".
    iPoseProof (wp_PyGC_Collect e d t interp heap own (traced_cycle ops)
      gc xdec dec with "Hgc Hthread Hshared Hdriver") as "#Hapi".
    iDestruct "Hshared" as "(#Hsave & _)".
    iPoseProof (wp__PyThreadState_GET rt _ _ t with "Hthread []") as "#Htls";
      first iApply cycle_thread.
    iPoseProof (wp_PyErr_GetRaisedException rt own take _ _ t
      with "Htake Hsave Htls []") as "#Hget"; first iApply cycle_pending.
    iEval (rewrite -exact_state) in "Hw".
    iPoseProof (wp_missing rt own with "Hclient Hapi Hget Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hw]". by rewrite -exact_state.
  Qed.
End Linked.
