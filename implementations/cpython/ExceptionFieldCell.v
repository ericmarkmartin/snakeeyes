From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields ReserveFields ReferenceWrappers ExceptionFieldsCode.

Local Open Scope string_scope.

Definition exception_member f :=
  match f with
  | Args => "args"
  | Trace => "traceback"
  | Link Cause => "cause"
  | Link ContextLink => "context"
  end.

Definition exception_addr p f := p at{struct_baseexception}ₗ (exception_member f).

Lemma exception_offsets :
  ly_size struct_baseexception = 72%nat ∧
  offset_of (sl_members struct_baseexception) "args" = Some 24%nat ∧
  offset_of (sl_members struct_baseexception) "traceback" = Some 40%nat ∧
  offset_of (sl_members struct_baseexception) "context" = Some 48%nat ∧
  offset_of (sl_members struct_baseexception) "cause" = Some 56%nat ∧
  offset_of (sl_members struct_baseexception) "suppress_context" = Some 64%nat.
Proof. vm_compute. done. Qed.

Lemma exception_index f : is_Some (index_of (sl_members struct_baseexception) (exception_member f)).
Proof. destruct f as [| |[]]; by eexists. Qed.

Definition exception_cast (cast a : loc) := Call (Val cast) [@{expr} (use{PtrOp} (Val a))%E].

Section Cell.
  Context `{!refinedcG Σ}.

  (* Keep the raw stored value. A nullable pointer can arrive as a
     block of zero bytes or as the canonical Caesium null pointer. *)
  Definition exception_cell p f v :=
    (loc_in_bounds p (ly_size struct_baseexception) ∗
     ⌜has_layout_loc (exception_addr p f) void*⌝ ∗
     ⌜is_Some (val_to_loc v)⌝ ∗ exception_addr p f ↦ v)%I.

  Lemma wp__PyBaseExceptionObject_cast cast p (Φ : val -> iProp Σ) :
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗
    Φ (val_of_loc p) -∗ WP call_ptr cast p {{ Φ }}.
  Proof.
    iIntros "Hfn HΦ". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    wps_bind. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply wps_return. iFrame "HΦ". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma read_exception_cast cast a p :
    has_layout_loc a void* ->
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗
    reads_ptr (a ↦ val_of_loc p) (exception_cast cast a) p.
  Proof.
    intros Ha. iIntros "#Hcast !>" (Φ) "Ha Hnext".
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    by iApply (wp__PyBaseExceptionObject_cast with "Hcast (Hnext Ha)").
  Qed.

  Lemma wp_exception_load (R : iProp Σ) base p f v (Φ : val -> iProp Σ) :
    reads_ptr R base p -∗ R -∗ exception_cell p f v -∗
    (R -∗ exception_cell p f v -∗ Φ v) -∗
    WP (use{PtrOp} (base at{struct_baseexception} (exception_member f)))%E {{ Φ }}.
  Proof.
    iIntros "#Hbase HR (#Hp & %Hl & %Hv & Hv) Hnext".
    wp_bind. iApply ("Hbase" with "HR"). iIntros "HR".
    wp_bind. iApply (wp_get_member with "Hp"); [apply val_to_of_loc|apply exception_index|]. iNext.
    destruct Hv as [q Hv].
    iApply (wp_reference_load _ _ _ _ Hl Hv with "Hv"). iIntros "Hv".
    iApply ("Hnext" with "HR [Hv]"). iFrame "Hp Hv". by eauto.
  Qed.
End Cell.
