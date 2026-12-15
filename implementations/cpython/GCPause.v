From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status.
From SnakeEyes.Examples.GC Require Import Code.
From SnakeEyes.CPython Require Import GCTrackFrame GCLinkControls GCControlCode GCControlState
  GCControl GCCollectFrame ReservePool ReserveHeap ReserveLink.

Local Ltac pause_jump :=
  iApply wps_goto; [by rewrite lookup_fmap /=|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Pause.
  Context `{!refinedcG Σ}.

  Definition pause_entries e d client : iProp Σ :=
    (state_entries e ∗ ∃ gc disable enable query,
      fntbl_entry client (impl_client_paused_collect gc disable enable query) ∗
      fntbl_entry gc (collect_body e d) ∗ fntbl_entry disable (control_body e Disable) ∗
      fntbl_entry enable (control_body e Enable) ∗ fntbl_entry query (control_body e Query))%I.

  (* This particular client needs neither the cycle driver nor even
     the pending field. Its only collection runs under Disable. *)
  Theorem wp_pause_physical e d client t interp old :
    pause_entries e d client -∗ gc_context e t interp -∗ switch_cell interp old -∗
    WP Call (Val client) [] {{ v, ⌜val_to_Z v i32 = Some (bool_code old)⌝ ∗
      gc_context e t interp ∗ switch_cell interp old }}.
  Proof.
    iIntros "[#Hstate Hentries] Hctx Hcell".
    iDestruct "Hentries" as (gc disable enable query) "(Hclient & Hcollect & Hdis & Hen & Hqry)".
    iPoseProof "Hstate" as "(_ & _ & #Hthread)".
    iApply (wp_call (val_of_loc client) [] with "Hclient"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    iExists (λ v, (⌜val_to_Z v i32 = Some (bool_code old)⌝ ∗
      gc_context e t interp ∗ switch_cell interp old)%I).
    iSplitL; last (iIntros (v) "Hv"; simpl; by iFrame).
    pause_jump. wps_bind.
    iPoseProof (wp_update_setting e t interp disable old false with "Hdis Hstate Hctx Hcell") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hctx & Hcell)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct old; pause_jump; wps_bind;
      iApply (wp_collect_guard with "Hcollect Hthread Hctx Hcell"); iIntros "Hctx Hcell";
      rewrite /collect_branch; iApply wps_exprs; iApply step_fupd_intro => //; iNext.
    1: wps_bind;
      iPoseProof (wp_update_setting e t interp enable false true with "Hen Hstate Hctx Hcell") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (r) "(_ & Hctx & Hcell)";
      iApply wps_exprs; iApply step_fupd_intro => //; iNext.
    all: pause_jump; wps_bind;
      iPoseProof (wp_query_setting with "Hqry Hstate Hctx Hcell") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (u) "H"; by iApply wps_return.
  Qed.

  (* Reuse the exact heap and scheduling interpretation from the
     allocation proof, including an arbitrary pending exception. *)
  Theorem wp_pause_reserved e d client t interp old a c pool cls mt w err z collecting word :
    gc_tls e = thread_tls c -> collection_enabled z = bool_code old ->
    pause_entries e d client -∗ reserve_heap a c pool t interp cls mt w err -∗
    allocation_controls interp collecting word z -∗
    WP Call (Val client) [] {{ v, ⌜val_to_Z v i32 = Some (bool_code old)⌝ ∗
      reserve_heap a c pool t interp cls mt w err ∗ allocation_controls interp collecting word z }}.
  Proof.
    iIntros (Htls Henabled) "Hcode (Hclass & Hpending & (#Hb & Htls & Hfield) & Hrest)
      ((#Hgc & Hcount & Hthreshold & Hcell) & Hbusy & Hbits)".
    iEval (rewrite Henabled) in "Hcell".
    iPoseProof (wp_pause_physical e d client t interp old with "Hcode [Htls Hfield] Hcell") as "Hcall".
    { rewrite /gc_context Htls. iFrame. by rewrite -reserve_interpreter_size. }
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & (_ & Htls & Hfield) & Hcell)".
    iEval (rewrite Htls) in "Htls". iSplit; first done.
    iSplitL "Hclass Hpending Htls Hfield Hrest".
    - iFrame "Hclass Hpending". rewrite /reserve_store. iFrame "Hrest". by iFrame "Hb ∗".
    - rewrite /allocation_controls /gc_controls Henabled. by iFrame "Hgc ∗".
  Qed.
End Pause.
