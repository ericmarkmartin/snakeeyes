From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Output Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch IndexedFrame SequenceProbe ListConcatCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma concat_layouts :
  ly_size struct_sequence = 80%nat ∧
  offset_of (sl_members struct_sequence) "sq_concat" = Some 8%nat ∧
  offset_of (sl_members struct_sequence) "sq_inplace_concat" = Some 64%nat ∧
  ly_size struct_number = 288%nat ∧
  offset_of (sl_members struct_number) "nb_add" = Some 0%nat ∧
  offset_of (sl_members struct_number) "nb_inplace_add" = Some 152%nat.
Proof. done. Qed.

Record concat_symbols := ConcatSymbols {
  cc_unhandled : loc; cc_message : loc; cc_check : loc; cc_decref : loc;
  cc_type : loc; cc_binary : loc; cc_inplace : loc; cc_null : loc; cc_error : loc
}.

Definition concat_body e :=
  impl_PySequence_Concat (cc_unhandled e) (cc_message e) (cc_check e)
    (cc_decref e) (cc_type e) (cc_binary e) (cc_null e) (cc_error e).

Definition inplace_concat_body e :=
  impl_PySequence_InPlaceConcat (cc_unhandled e) (cc_message e) (cc_check e)
    (cc_decref e) (cc_type e) (cc_inplace e) (cc_null e) (cc_error e).

Definition concat_slot (inplace : bool) : var_name :=
  if inplace then "sq_inplace_concat" else "sq_concat".

Definition concat_select (m : loc) inplace :=
  sequence_select m struct_sequence (concat_slot inplace).

Section Probe.
  Context `{!refinedcG Σ}.

  Definition concat_method inplace table target :=
    nullable_method table struct_sequence (concat_slot inplace) target.

  Lemma wps_concat_test m table inplace target join yes no Q Φ :
    has_layout_loc m void* -> m ↦ val_of_loc table -∗ concat_method inplace table target -∗
    (m ↦ val_of_loc table -∗ concat_method inplace table target -∗
      WPs (if target is Some _ then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: (use{PtrOp} (Val m)) &&{PtrOp, PtrOp, i32}
      (concat_select m inplace) then yes else no) {{ Q, Φ }}.
  Proof.
    apply wps_sequence_test. destruct inplace; by eexists.
  Qed.

  (* Restore the slot field before calling the method. A callback can
     modify the receiver while this frame retains only stack locals. *)
  Lemma wps_concat_invoke a b m result p q table inplace fn Q Ψ Φ :
    has_layout_loc a void* -> has_layout_loc b void* -> has_layout_loc m void* ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ m ↦ val_of_loc table -∗ result ↦|void*| -∗
    concat_method inplace table (Some fn) -∗
    (concat_method inplace table (Some fn) -∗
      WP call_pair (fn_loc fn) p q {{ pointer_result Φ }}) -∗
    (∀ v, a ↦|void*| -∗ b ↦|void*| -∗ m ↦|void*| -∗ result ↦|void*| -∗
      Φ v -∗ Ψ v) -∗
    WPs (Val result <-{PtrOp} Call (concat_select m inplace)
      [(use{PtrOp} (Val a))%E; (use{PtrOp} (Val b))%E];
      Return (use{PtrOp} (Val result))) {{ Q, Ψ }}.
  Proof.
    iIntros (Ha Hb Hm) "Ha Hb Hm Hr Hmethod Hcall Hnext".
    iApply (wps_sequence_invoke a b m result p (val_of_loc q) _ void* table
      struct_sequence (concat_slot inplace) fn Q Ψ Φ ltac:(destruct inplace; by eexists) Ha Hm
      with "Ha [Hb] Hm Hr Hmethod Hcall Hnext").
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iSplit; first done. by iApply (forget_pointer _ _ Hb with "Hb").
  Qed.
End Probe.
