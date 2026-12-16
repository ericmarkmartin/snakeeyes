From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Modules ImportCache RelativeNames ImportLevel ImportBytes.
From SnakeEyes.Iris Require Import ImportLevel.
From SnakeEyes.CAPI Require Import Unary Stack Forward Reference ImportLevel
  AsciiConversion Exception Discard ImportBytes OptionalObject ThenClear.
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

  (* A verified specialization can implement just this call shape.
     Full object_api still suffices for wp_top below. *)
  Lemma wp_top_call client api p (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_top api) -∗
    WP import_call id api (p,NULL_loc,NULL_loc,NULL_loc,i2v 0 i32) {{ Φ }} -∗
    WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hfn H".
    iApply (wp_unary with "Hfn"). iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Harg"); first done. iIntros "Harg".
    iApply @wp_value. iApply @wp_value. iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "H"). iIntros (v) "Hpost". iApply wps_return.
    iFrame "Hpost". by iApply (forget_pointer _ _ Hframe with "Harg").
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
    by iApply (wp_top_call with "Hfn H").
  Qed.

  Local Notation request := (λ input,import_bytes m input None None None 0).

  (* Both generated top-level wrappers have the same function body.
     Their contracts differ in the loan expected for the receiver. *)
  Lemma wp_top_bytes client api arg input w :
    direct_input m input w ->
    fntbl_entry client (impl_client_top_bytes api) -∗
    bytes_entry m runtime owned api -∗ name arg input -∗ runtime w None -∗
    WP call_ptr client arg.1 {{ v,
      name arg input ∗ object_post runtime owned (request input w) v }}.
  Proof.
    iIntros (Hvalid) "Hfn Hapi Hp Hw". iEval (rewrite bytes_equiv) in "Hapi".
    iApply (wp_top_call client api arg.1 _ with "Hfn").
    by iApply ("Hapi" with "[//] Hp Hw").
  Qed.

  Variable exception_type : W -> E -> loc.
  Local Notation release := (release_value (module_ops (registry (resolution m)))).

  Lemma wp_import_indicator client occurred drop top api arg input w :
    direct_input m input w ->
    fntbl_entry client (impl_client_import_indicator occurred drop top) -∗
    fntbl_entry top (impl_client_top_bytes api) -∗
    bytes_entry m runtime owned api -∗ decref_spec runtime owned release drop -∗
    occurred_spec runtime exception_type occurred -∗ name arg input -∗ runtime w None -∗
    WP call_ptr client arg.1 {{ v,name arg input ∗
      ∃ out after, ⌜close_request m input w out after⌝ ∗
        ⌜indicator_value exception_type after (pending out) v⌝ ∗ runtime after (pending out) }}.
  Proof.
    iIntros (Hvalid) "Hfn Htop Hapi Hdrop Hoccurred Hname Hw".
    iApply (wp_discard_object runtime owned release exception_type client occurred top drop
      arg.1 (name arg input) (request input w) with "Hfn Hdrop Hoccurred").
    by iApply (wp_top_bytes top api arg input w Hvalid with "Htop Hapi Hname Hw").
  Qed.

  Lemma wp_repeat_steps client gate top p Φ :
    fntbl_entry client (impl_client_repeat_import gate top) -∗
    if_clear gate top p Φ -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iApply (wp_then_clear gate top p Φ "receiver" (impl_client_repeat_import gate top) client).
    repeat split; done.
  Qed.

  (* The second import starts after all effectful cleanup, including
     any resurrection. Its input assumptions are required in that
     state, and only on the clear-indicator path. *)
  Lemma wp_repeat_import client gate occurred drop top api arg input w :
    direct_input m input w ->
    (∀ value mid, close_request m input w (Returned value) mid -> direct_input m input mid) ->
    fntbl_entry client (impl_client_repeat_import gate top) -∗
    fntbl_entry gate (impl_client_import_indicator occurred drop top) -∗
    fntbl_entry top (impl_client_top_bytes api) -∗
    bytes_entry m runtime owned api -∗ decref_spec runtime owned release drop -∗
    occurred_spec runtime exception_type occurred -∗ test_indicator runtime exception_type -∗
    name arg input -∗ runtime w None -∗
    WP call_ptr client arg.1 {{ v,name arg input ∗ object_post runtime owned
      (Effects.chain (close_request m input) (λ _,request input) w) v }}.
  Proof.
    iIntros (Hvalid Hnext) "Hfn Hgate #Htop #Hapi Hd Ho #Htest Hp Hw".
    iApply (wp_repeat_steps with "Hfn").
    iPoseProof (wp_import_indicator gate occurred drop top api arg input w Hvalid
      with "Hgate Htop Hapi Hd Ho Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as ([x|e] mid Hfirst Hi) "Hw".
    - iRight. iSplitR.
      { iExists NULL_loc. iSplit; first done. iApply wp_if_precond_null. }
      iPoseProof (wp_top_bytes top api arg input mid (Hnext x mid Hfirst)
        with "Htop Hapi Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (z) "[$ H]".
      iDestruct "H" as (out last Hsecond) "H". iExists out,last. iFrame.
      iPureIntro. by exists (Returned x),mid.
    - iLeft. iDestruct ("Htest" $! mid e with "Hw") as "[Ht Hw]".
      iSplitL "Ht"; first by iExists (exception_type mid e); iFrame.
      iFrame "Hp". iExists (Raised e),mid. iSplit; first by iPureIntro; exists (Raised e),mid.
      iFrame "Hw". iPureIntro. apply val_to_of_loc.
  Qed.
End Clients.
