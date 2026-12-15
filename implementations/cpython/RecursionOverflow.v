From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack Branch CString.
From SnakeEyes.CPython Require Import TypeChecks LongWord GCLinkFields BufferRequest
  RecursionCode RecursionBudget.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record recursion_symbols := RecursionSymbols {
  recursion_error : loc;
  recursion_fatal : loc;
  recursion_format : loc;
  recursion_function : loc;
  recursion_abort : loc;
  recursion_report : loc;
  recursion_slow : loc;
  recursion_test : loc;
  recursion_enter_t : loc;
  recursion_leave_t : loc
}.

Definition recursion_slow_body e :=
  impl__Py_CheckRecursiveCall (recursion_error e) (recursion_fatal e)
    (recursion_format e) (recursion_function e) (recursion_abort e) (recursion_report e).

Definition recursion_message := abstract_bytes "maximum recursion depth exceeded%s".

Section Overflow.
  Context `{!refinedcG Σ}.
  Variable e : recursion_symbols.

  (* The checked four-argument formatter can run while headroom is
     raised. Its obligation includes restoring both recursion fields. *)
  Definition recursion_diagnostic (t msg : loc) q bytes n (Q : iProp Σ) : iProp Σ :=
    (∃ exc share fmt, ⌜has_layout_loc (recursion_error e) void*⌝ ∗
       recursion_error e ↦{share} val_of_loc exc ∗
       cstring_fraction (recursion_format e) fmt recursion_message ∗
       (recursion_error e ↦{share} val_of_loc exc -∗
        cstring_fraction (recursion_format e) fmt recursion_message -∗
        recursion_cells t n 1 -∗ cstring_fraction msg q bytes -∗
        WP Call (Val (recursion_report e)) [Val t; Val exc; Val (recursion_format e); Val msg]
          {{ _, recursion_cells t n 1 ∗ cstring_fraction msg q bytes ∗ Q }}))%I.

  Lemma wp_recursion_report (a b t msg : loc) q bytes n Q :
    has_layout_loc a void* -> has_layout_loc b void* ->
    recursion_diagnostic t msg q bytes n Q -∗ recursion_cells t n 1 -∗
    cstring_fraction msg q bytes -∗ a ↦ val_of_loc t -∗ b ↦ val_of_loc msg -∗
    WP Call (Val (recursion_report e)) [@{expr} use{PtrOp} (Val a);
         use{PtrOp} (Val (recursion_error e)); &(Val (recursion_format e)); use{PtrOp} (Val b)]
      {{ _, a ↦ val_of_loc t ∗ b ↦ val_of_loc msg ∗
        recursion_cells t n 1 ∗ cstring_fraction msg q bytes ∗ Q }}.
  Proof.
    iIntros (Ha Hb) "Hdiag Hcells Hmsg Ha Hb".
    iDestruct "Hdiag" as (exc share fmt Hcell) "(Hcell & Hformat & Hcall)".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf.
    iApply @wp_value. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "(Hcall Hcell Hformat Hcells Hmsg)").
    iIntros (v) "H". by iFrame.
  Qed.

  (* The ordinary GIL path calls the slow helper with a negative
     budget and no active overflow handling. Raising headroom brackets
     the formatter, and the increment cancels the entry decrement. *)
  Theorem wp__Py_CheckRecursiveCall t msg q bytes n Q :
    n <= 0 -> n + 1 ∈ i32 ->
    fntbl_entry (recursion_slow e) (recursion_slow_body e) -∗
    recursion_diagnostic t msg q bytes n Q -∗
    recursion_cells t n 0 -∗ cstring_fraction msg q bytes -∗
    WP call_pair (recursion_slow e) t msg {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      recursion_cells t (n + 1) 0 ∗ cstring_fraction msg q bytes ∗ Q }}.
  Proof.
    iIntros (Hn Hinc) "Hapi Hdiag (#Ht & Hleft & Hroom) Hmsg".
    iApply (wp_type_pair_named "tstate" "where" with "Hapi"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb". rewrite /local_blocks /local_post.
    iPoseProof (read_recursion_field a t "recursion_headroom" Ha ltac:(by eexists)
      with "Ht") as "#Hr".
    iPoseProof (read_recursion_field a t "c_recursion_remaining" Ha ltac:(by eexists)
      with "Ht") as "#Hl".
    recursion_jump. wps_bind.
    iApply (wp_signed_cell with "Hr Ha Hroom"). iIntros (u Hu) "Ha Hroom".
    iApply (wps_if _ _ _ _ _ _ _ _ Hu). recursion_jump. wps_bind.
    iApply wp_left_operand.
    iApply (wp_signed_cell with "Hl Ha Hleft"). iIntros (v Hv) "Ha Hleft".
    iApply (wp_int_le _ _ _ n 0); [done|done|]. iNext.
    rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    recursion_jump.
    iApply (wps_adjust_signed _ _ _ 0 AddOp 1 with "Hr Ha Hroom"); [done|done|].
    iIntros "Ha Hroom". wps_bind.
    iPoseProof (wp_recursion_report _ _ _ _ _ _ _ _ Ha Hb
      with "Hdiag [$Ht $Hleft $Hroom] Hmsg Ha Hb") as "H".
    iApply (wp_wand with "H"). iIntros (r) "(Ha & Hb & (_ & Hleft & Hroom) & Hmsg & HQ)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    iApply (wps_adjust_signed _ _ _ 1 SubOp 0 with "Hr Ha Hroom"); [done|done|].
    iIntros "Ha Hroom".
    iApply (wps_adjust_signed _ _ _ n AddOp (n + 1) with "Hl Ha Hleft"); [done|done|].
    iIntros "Ha Hleft". wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    by iFrame "Ha Hb Ht Hleft Hroom Hmsg HQ".
  Qed.
End Overflow.
