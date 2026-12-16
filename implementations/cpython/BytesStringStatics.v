From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary StringBuffers.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell BytesNewFrame BytesNewRow
  BytesNewStatics BytesNewEmpty BytesNewCharacter CStringLength BytesStringCode BytesStringFrame
  BytesStringBranch.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Statics.
  Context `{!refinedcG Σ}.

  Theorem wp_PyBytes_FromString_empty d api scan src q :
    fntbl_entry api (bytes_string_body d scan) -∗ strlen_bytes scan -∗
    fntbl_entry (bn_empty d) (impl_bytes_get_empty (bn_runtime d)) -∗
    loc_in_bounds (bn_runtime d) (ly_size struct_runtime) -∗ src ↦{q} terminated [] -∗
    WP call_ptr api src {{ v,
      ⌜v = val_of_loc (bytes_empty (bn_runtime d))⌝ ∗ src ↦{q} terminated [] }}.
  Proof.
    iIntros "Hfn Hscan Hempty Hrt Hsrc".
    iApply (wp_bytes_string_branch _ _ _ _ _ [] with "Hfn Hscan Hsrc"); [set_solver|done|].
    iIntros (a b c) "Ha Hb Hc Hsrc". bytes_new_jump. wps_bind.
    iPoseProof (wp_bytes_get_empty with "Hempty Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "->". iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_integer with "Hb") as "Hb". by iFrame.
  Qed.

  Theorem wp_PyBytes_FromString_char d api scan src q b :
    b ≠ byte0 ->
    fntbl_entry api (bytes_string_body d scan) -∗ strlen_bytes scan -∗
    loc_in_bounds (bn_runtime d) (ly_size struct_runtime) -∗ src ↦{q} terminated [b] -∗
    WP call_ptr api src {{ v,
      ⌜v = val_of_loc (bytes_char (bn_runtime d) b)⌝ ∗ src ↦{q} terminated [b] }}.
  Proof.
    iIntros (Hno) "Hfn Hscan Hrt Hsrc".
    iApply (wp_bytes_string_branch _ _ _ _ _ [b] with "Hfn Hscan Hsrc"); [set_solver|done|].
    iIntros (a n c) "Ha Hn Hc Hsrc". bytes_new_jump. wps_bind.
    have Hsplit : terminated [b] = [MByte b None] ++ [MByte byte0 None] by done.
    iEval (rewrite Hsplit heap_mapsto_app) in "Hsrc". iDestruct "Hsrc" as "[Hsrc Hzero]".
    iApply wp_operand. iApply wp_left_operand.
    iApply (wp_bytes_char_index with "Ha Hsrc"). iIntros (u Hu) "Ha Hsrc".
    iApply (wp_bytes_char _ _ _ _ Hu with "Hrt").
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
    iIntros (Hc) "Hc". iApply (wps_bytes_string_return with "Ha Hn [$Hc]"); first done.
    rewrite Hsplit heap_mapsto_app. by iFrame.
  Qed.
End Statics.
