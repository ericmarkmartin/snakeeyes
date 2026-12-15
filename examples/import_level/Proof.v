From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Codecs Modules ImportCache RelativeNames ImportLevel.
From SnakeEyes.Iris Require Import ImportLevel.
From SnakeEyes.CAPI Require Import Unary Stack Forward Reference ImportLevel.
From SnakeEyes.Examples.ImportLevel Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Lemma wp_objects client api :
    fntbl_entry client (impl_client_objects api) -∗
    object_api m runtime receiver owned api -∗ object_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p g l f v key globals locals fromlist level w Hv)
      "Hp Hg Hl Hf Hw".
    iPoseProof ("Hapi" $! p g l f v key globals locals fromlist level w
      with "[//] Hp Hg Hl Hf Hw") as "Hcall".
    iApply (wp_forward [("name", PtrOp); ("globals", PtrOp); ("locals", PtrOp);
      ("fromlist", PtrOp); ("level", IntOp i32)] client api
      [val_of_loc p; val_of_loc g; val_of_loc l; val_of_loc f; v] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_bytes client api :
    fntbl_entry client (impl_client_bytes api) -∗
    bytes_api m runtime receiver owned api -∗ bytes_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p g l f v key globals locals fromlist level w Hv)
      "Hp Hg Hl Hf Hw".
    iPoseProof ("Hapi" $! p g l f v key globals locals fromlist level w
      with "[//] Hp Hg Hl Hf Hw") as "Hcall".
    iApply (wp_forward [("name", PtrOp); ("globals", PtrOp); ("locals", PtrOp);
      ("fromlist", PtrOp); ("level", IntOp i32)] client api
      [val_of_loc p.1; val_of_loc g; val_of_loc l; val_of_loc f; v] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_top client api p key s w :
    payload (strings (codec_ops (module_ops (registry (resolution m))))) w key = Some s ->
    s <> [] -> first_part s = None ->
    fntbl_entry client (impl_client_top api) -∗
    object_api m runtime receiver owned api -∗ live_argument receiver p (Some key) -∗
    runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p (Some key) ∗
      object_post runtime owned (direct_result m key w) v }}.
  Proof.
    iIntros (Htext Hne Hplain) "Hfn Hapi Hp Hw".
    iPoseProof (wp_top_level m runtime receiver owned api p key s w
      Htext Hne Hplain with "Hapi Hp Hw") as "H".
    iApply (wp_unary with "Hfn"). iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Harg"); first done. iIntros "Harg".
    iApply @wp_value. iApply @wp_value. iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "H"). iIntros (v) "Hpost". iApply wps_return.
    iFrame "Hpost". by iApply (forget_pointer _ _ Hframe with "Harg").
  Qed.
End Clients.
