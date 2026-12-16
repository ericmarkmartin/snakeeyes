From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import BufferMethods IntegerCell UnicodeInline UTF8ViewRead UTF8ViewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Ensure.
  Context `{!refinedcG Σ}.

  Lemma wps_view_missing e a p k size join yes no blocks Φ :
    has_layout_loc a void* ->
    view_entries e -∗ a ↦ val_of_loc p -∗ wp_if_precond k -∗ view_meta p k size -∗
    (a ↦ val_of_loc p -∗ view_meta p k size -∗
      WPs (if bool_decide (k = NULL_loc) then yes else no) {{ blocks, Φ }}) -∗
    WPs (if{IntOp i32, join}: BinOp (EqOp i32) PtrOp PtrOp (Call (Val (view_pointer e)) [use{PtrOp} (Val a)]%E)
      (Val NULL_loc) then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "Hfn Ha Hk Hmeta Hnext". wps_bind.
    iApply wp_left_operand. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_PyUnicode_UTF8 with "Hfn Hmeta") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hmeta]".
    iApply (wp_pointer_null with "Hk"). destruct (bool_decide (k = NULL_loc)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha Hmeta").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Ha Hmeta").
  Qed.

  Definition view_status (P : Z -> iProp Σ) (v : val) :=
    (∃ status, ⌜val_to_Z v i32 = Some status⌝ ∗ P status)%I.

  (* In the GIL build there is no intervening effect between the two
     pointer tests. Both reads therefore see the same stored pointer.
     The writer obligation belongs only to the null branch. *)
  Theorem wp_unicode_ensure_utf8 api e fill p k size (P : Z -> iProp Σ) :
    fntbl_entry api (impl_unicode_ensure_utf8 (view_pointer e) fill) -∗
    view_entries e -∗ wp_if_precond k -∗ view_meta p k size -∗
    (if bool_decide (k = NULL_loc) then
       (view_meta p k size -∗ WP call_ptr fill p {{ view_status P }})%I
     else (view_meta p k size -∗ P 0)%I) -∗
    WP call_ptr api p {{ view_status P }}.
  Proof.
    iIntros "Hfn #Hentries Hk Hmeta Hcase".
    iApply (wp_one_local_layout (it_layout i32) "unicode" "err" with "Hfn"); [done|done|done|].
    iIntros (a err Ha) "Ha Herr". data_jump.
    iApply (wps_set_integer _ _ _ 0 with "Herr"); first done. iIntros "Herr".
    iApply (wps_view_missing _ _ _ _ _ _ _ _ _ _ Ha with "Hentries Ha Hk Hmeta"). iIntros "Ha Hmeta".
    case_bool_decide as Hnull.
    - data_jump.
      iAssert (wp_if_precond k) with "[]" as "Hk". { rewrite Hnull. iApply wp_if_precond_null. }
      iApply (wps_view_missing _ _ _ _ _ _ _ _ _ _ Ha with "Hentries Ha Hk Hmeta"). iIntros "Ha Hmeta".
      rewrite bool_decide_true; last done. data_jump. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iSpecialize ("Hcase" with "Hmeta"). iApply (wp_wand with "Hcase").
      iIntros (v) "(%status & %Hv & HP)".
      iPoseProof (forget_integer with "Herr") as "Herr".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Herr"). iIntros "Herr".
      data_jump. data_jump. wps_bind.
      iApply (wp_read_integer with "Herr"). iIntros (r Hr) "Herr".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_integer with "Herr") as "Herr".
      iApply wps_return. rewrite /frame_post /view_status. by iFrame.
    - data_jump. data_jump. wps_bind.
      iApply (wp_read_integer with "Herr"). iIntros (r Hr) "Herr".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_integer with "Herr") as "Herr".
      iApply wps_return. rewrite /frame_post /view_status. iFrame. iExists 0.
      iSplit; first done. by iApply "Hcase".
  Qed.
End Ensure.
