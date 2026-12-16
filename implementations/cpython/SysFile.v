From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract StreamWrite.
From SnakeEyes.CAPI Require Import Binary Branch StackPair.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread SysFormatCode SysFormatBinding.
Local Open Scope string_scope.
Local Opaque struct_runtime struct_statics struct_singletons struct_strings
  struct_identifiers struct_write_name struct_literal_ascii.

Local Ltac file_jump :=
  iApply wps_goto; [reflexivity|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Write.
  Context `{!refinedcG Σ}.

  (* A missing stream has left its exception pending. This branch returns
     before reading the method name or dereferencing either argument. *)
  Lemma wp_missing_file e (msg : loc) v (Φ : val -> iProp Σ) :
    val_to_loc v = Some NULL_loc ->
    fntbl_entry (stream_helper e) (send_body e) -∗
    Φ (i2v (-1) i32) -∗
    WP Call (Val (stream_helper e)) [Val msg; Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn H".
    iApply (wp_pair_local_values (void*) "unicode" "file" "result" with "Hfn");
      [done|done|done|apply val_of_loc_n_length|exact (val_to_loc_length v (ex_intro _ _ Hv))|].
    iIntros (a b r Ha Hb) "Ha Hb Hr". file_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    file_jump. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
    iNext. iApply wps_return. iFrame "Hr H".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_reference _ _ _ Hb Hv with "Hb").
  Qed.

  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable ptr : O -> loc.
  Variable e : stream_symbols.

  Definition send_status (out : api_result unit E) :=
    match out with Returned _ => i2v 0 i32 | Raised _ => i2v (-1) i32 end.

  (* Link the exact receiver, interned name and Unicode argument to the
     method call. A successful write owns a result even when it aliases
     the receiver. The temporary is released before returning zero. *)
  Theorem wp_sys_pyfile_write_unicode file msg (Φ : api_result unit E -> iProp Σ) :
    fntbl_entry (stream_helper e) (send_body e) -∗
    loc_in_bounds (stream_runtime e) (ly_size struct_runtime) -∗
    physical runtime owned ptr -∗ loc_in_bounds (ptr file) 0 -∗
    run (transmit (write runtime owned ptr e) (drop ptr e) file) msg Φ -∗
    WP call_pair (stream_helper e) (ptr msg) (ptr file)
      {{ v, ∃ out, ⌜v = send_status out⌝ ∗ Φ out }}.
  Proof.
    iIntros "#Hfn #Hr #Hphysical #Hlive Hcall".
    iApply (wp_pair_local (void*) "unicode" "file" "result" with "Hfn"); try done.
    iIntros (a b tmp Ha Hb) "Ha Hb Htmp". file_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_test_nonnull with "Hlive").
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. file_jump. file_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (read_write_name with "Hr") as "#Hname".
    iApply "Hname". iIntros "_".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct (inspect_result with "Hphysical H") as ([x|err]) "[Hv H]".
    - iDestruct "Hv" as "[%Hv #Hx]". destruct Hv as [-> Hnz].
      iApply (wps_store _ _ _ PtrOp with "Htmp"); first apply val_of_loc_n_length.
      iIntros (Ht) "Htmp". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Ht with "Htmp"). iIntros "Htmp".
      iApply (wp_test_nonnull with "Hx"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      file_jump. file_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
      iApply (wp_ptr_local _ _ _ Ht with "Htmp"). iIntros "Htmp".
      iApply (wp_cast_loc _ _ (ptr x)); first apply val_to_of_loc. iNext.
      iApply (wp_wand with "H"). iIntros (u) "H".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ht with "Htmp") as "Htmp".
      iFrame "Ha Hb Htmp". iExists (Returned tt). by iFrame.
    - iDestruct "Hv" as %Hv.
      iApply (wps_store _ _ _ PtrOp with "Htmp"); first exact (val_to_loc_length v (ex_intro _ _ Hv)).
      iIntros (Ht) "Htmp". wps_bind. iApply wp_left_operand.
      iApply (wp_reference_load _ _ _ _ Ht Hv with "Htmp"). iIntros "Htmp".
      iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      file_jump. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. iApply wps_return.
      iPoseProof (forget_reference _ _ _ Ht Hv with "Htmp") as "Htmp".
      iFrame "Ha Hb Htmp". iExists (Raised err). by iFrame.
  Qed.
End Write.
