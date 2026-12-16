From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import UnicodeWriteCode UnicodeSized ArgumentFrame Probe.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record write_env := WriteEnv {
  wr_index : loc; wr_value : loc; wr_index_message : loc; wr_value_message : loc;
  wr_bad : loc; wr_set : loc; wr_feature : loc; wr_data : loc; wr_length : loc;
  wr_compact : loc; wr_max : loc; wr_unit : loc; wr_type : loc; wr_kind : loc;
  wr_check : loc; wr_ascii : loc; wr_system : loc; wr_locked : loc; wr_modify : loc
}.

Definition write_body e :=
  impl_PyUnicode_WriteChar (wr_index e) (wr_value e) (wr_index_message e) (wr_value_message e)
    (wr_bad e) (wr_set e) (wr_feature e) (wr_data e) (wr_length e) (wr_compact e)
    (wr_max e) (wr_unit e) (wr_type e) (wr_kind e) (wr_check e).

Definition modify_check e :=
  impl_unicode_check_modifiable (wr_system e) (wr_locked e) (wr_set e) (wr_modify e).

Definition write_blocks e a j x := argument_blocks (write_body e) [a; j; x].

Definition write_layout a j x :=
  has_layout_loc a void* ∧ has_layout_loc j (it_layout i64) ∧ has_layout_loc x (it_layout u32).

Definition unicode_write (api p : loc) (iv cv : val) :=
  Call (Val api) [Val p; Val iv; Val cv].

Ltac write_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition write_args a j x p iv cv :=
    (a ↦ val_of_loc p ∗ j ↦ iv ∗ x ↦ cv ∗ emp)%I.

  Definition write_post a j x p iv cv Φ r := (write_args a j x p iv cv ∗ Φ r)%I.

  Definition write_report e why (R : iProp Σ) :=
    match why with
    | NotCompact => WP Call (Val (wr_bad e)) [] {{ _, R }}
    | InvalidIndex => WP text_set (wr_set e) (wr_index e) (wr_index_message e) {{ _, R }}
    | NotWritable => WP text_set (wr_set e) (wr_system e) (wr_locked e) {{ _, R }}
    | TooWide => WP text_set (wr_set e) (wr_value e) (wr_value_message e) {{ _, R }}
    | _ => False
    end%I.

  Lemma wps_status_error op Q Φ :
    WP op {{ _, Φ (i2v (-1) i32) }} -∗
    WPs (expr: op; Return (UnOp NegOp (IntOp i32) (i2v 1 i32))) {{ Q, Φ }}.
  Proof.
    iIntros "Hrun". wps_bind. iApply (wp_wand with "Hrun"). iIntros (v) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. by iApply wps_return.
  Qed.

  (* The loan ends before constructing a diagnostic. This is also the
     boundary for exception callbacks that can reenter the runtime. *)
  Theorem wp_unicode_check_modifiable e p P (b : bool) Φ :
    fntbl_entry (wr_check e) (modify_check e) -∗
    reads_flag P (call_ptr (wr_modify e) p) b -∗ P -∗
    (P -∗ if b then Φ (i2v 0 i32) else write_report e NotWritable (Φ (i2v (-1) i32))) -∗
    WP call_ptr (wr_check e) p {{ Φ }}.
  Proof.
    iIntros "Hfn #Htest HP Hnext".
    iApply (wp_pointer_blocks "unicode" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". write_jump. wps_bind. iApply wp_right_operand.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply ("Htest" with "HP"). iIntros (v Hv) "HP".
    iSpecialize ("Hnext" with "HP"). iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z b)); [done|done|]. iNext.
    destruct b.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. write_jump. write_jump.
      iApply wps_return. by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. write_jump.
      iApply wps_status_error. rewrite /AddrOf.
      iApply (wp_wand with "Hnext"). iIntros (r) "Hout". by iFrame.
  Qed.
End Frame.
