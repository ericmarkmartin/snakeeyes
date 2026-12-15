From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields SequenceCheck LongCode LongValue.

Local Open Scope string_scope.

Lemma long_layout :
  ly_size struct__longobject = 32%nat /\ ly_size struct__PyLongValue = 16%nat /\
  offset_of (sl_members struct__longobject) "long_value" = Some 16%nat /\
  offset_of (sl_members struct__PyLongValue) "lv_tag" = Some 0%nat /\
  offset_of (sl_members struct__PyLongValue) "ob_digit" = Some 8%nat /\
  ly_size (it_layout u32) = 4%nat.
Proof. done. Qed.

Definition long_payload p := p at{struct__longobject}ₗ "long_value".
Definition payload_expr (a : loc) :=
  ((!{PtrOp} (Val a)) at{struct__longobject} "long_value")%E.
Definition tag_expr a :=
  (use{IntOp u64} ((payload_expr a) at{struct__PyLongValue} "lv_tag"))%E.

Definition digit_address p i :=
  (((long_payload p) at{struct__PyLongValue}ₗ "ob_digit") offset{it_layout u32}ₗ i).
Definition digit_expr a it e :=
  (use{IntOp u32} (((payload_expr a) at{struct__PyLongValue} "ob_digit")
    at_offset{it_layout u32, PtrOp, IntOp it} e))%E.

Section Long.
  Context `{!refinedcG Σ}.

  Definition long_tag p tag : iProp Σ :=
    (loc_in_bounds p (ly_size struct__longobject) ∗
      int_field (long_payload p) struct__PyLongValue "lv_tag" u64 tag)%I.

  Definition digit_cell p i d : iProp Σ :=
    (loc_in_bounds p (ly_size struct__longobject) ∗
      loc_in_bounds (long_payload p) (ly_size struct__PyLongValue) ∗
      loc_in_bounds (digit_address p i) 0 ∗
      ⌜has_layout_loc (digit_address p i) (it_layout u32)⌝ ∗
      ∃ q v, ⌜val_to_Z v u32 = Some d⌝ ∗ digit_address p i ↦{q} v)%I.

  (* The high digit lives at count - 1. Allocation bounds and fractional
     ownership cover each accessed word beyond the static one-element
     array declaration, just as for variable-sized tuple payloads. *)
  Fixpoint digit_cells p count ds : iProp Σ :=
    match ds with
    | [] => emp
    | d :: tail => digit_cell p (count - 1)%Z d ∗ digit_cells p (count - 1)%Z tail
    end%I.

  Definition long_cells p tag ds : iProp Σ :=
    (long_tag p tag ∗ digit_cells p (Z.of_nat (length ds)) ds)%I.

  Lemma read_payload_address a p :
    has_layout_loc a void* -> loc_in_bounds p (ly_size struct__longobject) -∗
    reads_ptr (a ↦ val_of_loc p) (payload_expr a) (long_payload p).
  Proof.
    iIntros (Ha) "#Hp !>". iIntros (Φ) "Ha HΦ".
    rewrite /payload_expr. wp_bind.
    iApply (read_local _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|by eexists|].
    iNext. by iApply "HΦ".
  Qed.

  Lemma wp_read_tag a p tag (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ long_tag p tag -∗
    (∀ v, ⌜val_to_Z v u64 = Some tag⌝ -∗ a ↦ val_of_loc p -∗ long_tag p tag -∗ Φ v) -∗
    WP tag_expr a {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha [#Hp Htag] HΦ".
    iPoseProof (read_payload_address a p Ha with "Hp") as "#Hread".
    iApply (read_int_field _ _ _ struct__PyLongValue "lv_tag" u64 tag _ ltac:(by eexists)
      with "Hread Ha Htag"). iIntros (v Hv) "Ha Htag".
    by iApply ("HΦ" with "[] Ha [$Hp $Htag]").
  Qed.

  Lemma wp_read_digit a p it iv i d (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> val_to_Z iv it = Some i ->
    a ↦ val_of_loc p -∗ digit_cell p i d -∗
    (∀ v, ⌜val_to_Z v u32 = Some d⌝ -∗ a ↦ val_of_loc p -∗ digit_cell p i d -∗ Φ v) -∗
    WP digit_expr a it (Val iv) {{ Φ }}.
  Proof.
    iIntros (Ha Hi) "Ha (#Hp & #Hpayload & #Hdigit & %Hlayout & Hcell) HΦ".
    iDestruct "Hcell" as (q v Hv) "Hcell".
    iPoseProof (read_payload_address a p Ha with "Hp") as "#Hread".
    rewrite /digit_expr. wp_bind.
    iApply ("Hread" with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_get_member with "Hpayload"); [apply val_to_of_loc|by eexists|]. iNext.
    wp_bind. iApply (wp_ptr_offset with "Hdigit"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hcell". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("HΦ" with "[] Ha [Hcell]"); first done.
    iFrame "Hp Hpayload Hdigit". iSplit; first done. iExists q, v. by iFrame.
  Qed.
End Long.
