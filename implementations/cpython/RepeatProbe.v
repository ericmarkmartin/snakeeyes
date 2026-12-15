From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Output Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch IndexedFrame ListRepeatCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma repeat_layouts :
  ly_size struct_sequence = 80%nat ∧
  offset_of (sl_members struct_sequence) "sq_repeat" = Some 16%nat ∧
  offset_of (sl_members struct_sequence) "sq_inplace_repeat" = Some 72%nat ∧
  ly_size struct_number = 288%nat ∧
  offset_of (sl_members struct_number) "nb_multiply" = Some 16%nat ∧
  offset_of (sl_members struct_number) "nb_inplace_multiply" = Some 168%nat.
Proof. done. Qed.

Record repeat_symbols := RepeatSymbols {
  rp_unhandled : loc; rp_message : loc; rp_number : loc; rp_check : loc; rp_decref : loc;
  rp_type : loc; rp_binary : loc; rp_inplace : loc; rp_null : loc; rp_error : loc
}.

Definition repeat_body e :=
  impl_PySequence_Repeat (rp_unhandled e) (rp_message e) (rp_number e) (rp_check e)
    (rp_decref e) (rp_type e) (rp_binary e) (rp_null e) (rp_error e).

Definition inplace_repeat_body e :=
  impl_PySequence_InPlaceRepeat (rp_unhandled e) (rp_message e) (rp_number e) (rp_check e)
    (rp_decref e) (rp_type e) (rp_inplace e) (rp_null e) (rp_error e).

Definition repeat_slot (inplace : bool) : var_name :=
  if inplace then "sq_inplace_repeat" else "sq_repeat".

Definition repeat_select (m : loc) inplace :=
  (use{PtrOp} ((!{PtrOp} (Val m)) at{struct_sequence} (repeat_slot inplace)))%E.

Section Probe.
  Context `{!refinedcG Σ}.

  Definition repeat_method inplace table target :=
    nullable_method table struct_sequence (repeat_slot inplace) target.

  Definition repeat_result (Φ : val -> iProp Σ) v :=
    (⌜is_Some (val_to_loc v)⌝ ∗ Φ v)%I.

  Lemma wps_repeat_test m table inplace target join yes no Q Φ :
    has_layout_loc m void* -> m ↦ val_of_loc table -∗ repeat_method inplace table target -∗
    (m ↦ val_of_loc table -∗ repeat_method inplace table target -∗
      WPs (if target is Some _ then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: (use{PtrOp} (Val m)) &&{PtrOp, PtrOp, i32}
      (repeat_select m inplace) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hm) "Hm Hmethod Hnext".
    iPoseProof (read_local m table Hm) as "#Hread".
    wps_bind. iApply (wp_method_check _ _ _ struct_sequence (repeat_slot inplace) target
      with "Hread Hm Hmethod"). { destruct inplace; by eexists. }
    iIntros "Hm Hmethod". destruct target.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Hm Hmethod").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Hm Hmethod").
  Qed.

  (* Restore the slot field before calling the method. A callback can
     modify the receiver while this frame retains only stack locals. *)
  Lemma wps_repeat_invoke a b m result p iv n table inplace fn Q Ψ Φ :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) -> has_layout_loc m void* ->
    val_to_Z iv i64 = Some n ->
    a ↦ val_of_loc p -∗ b ↦ iv -∗ m ↦ val_of_loc table -∗ result ↦|void*| -∗
    repeat_method inplace table (Some fn) -∗
    (repeat_method inplace table (Some fn) -∗
      WP call_index (fn_loc fn) p iv {{ repeat_result Φ }}) -∗
    (∀ v, a ↦|void*| -∗ b ↦|it_layout i64| -∗ m ↦|void*| -∗ result ↦|void*| -∗
      Φ v -∗ Ψ v) -∗
    WPs (Val result <-{PtrOp} Call (repeat_select m inplace)
      [(use{PtrOp} (Val a))%E; (use{IntOp i64} (Val b))%E];
      Return (use{PtrOp} (Val result))) {{ Q, Ψ }}.
  Proof.
    iIntros (Ha Hb Hm Hi) "Ha Hb Hm Hr Hmethod Hcall Hnext".
    iDestruct "Hmethod" as "[%Hnil|Hfield]"; first naive_solver.
    iPoseProof (read_local m table Hm) as "#Hread".
    iPoseProof (read_field _ _ _ struct_sequence (repeat_slot inplace) (fn_loc fn)
      with "Hread") as "#Hslot". { destruct inplace; by eexists. }
    wps_bind. iApply wp_call_bind.
    iApply ("Hslot" with "[$Hm $Hfield]"). iIntros "[Hm Hfield]". simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iPoseProof ("Hcall" with "[Hfield]") as "Hrun"; first by iRight.
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv HΦ]".
    destruct Hv as [q Hv]. destruct (ptr_layout _ _ Hv) as [Hval Hcast].
    iApply (wps_store _ _ _ PtrOp with "Hr"); first done. iIntros (Hr) "Hr".
    wps_bind. iApply (wp_deref with "Hr"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hr". rewrite Hcast. iApply wps_return.
    iApply ("Hnext" with "[Ha] [Hb] [Hm] [Hr] HΦ").
    - by iApply (forget_pointer with "Ha").
    - by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
    - by iApply (forget_pointer with "Hm").
    - iExists v. by iFrame.
  Qed.
End Probe.
