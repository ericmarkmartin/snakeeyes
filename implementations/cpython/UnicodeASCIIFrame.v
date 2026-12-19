From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import NamedLocals ReserveCells UnicodeASCIICode.

Local Open Scope string_scope.
Local Open Scope list_scope.

Record uca_symbols := UCASymbols {
  uca_kind : loc; uca_data : loc; uca_length : loc;
  uca_read : loc; uca_strlen : loc; uca_memcmp : loc
}.

Definition uca_body e :=
  impl_PyUnicode_CompareWithASCIIString (uca_data e) (uca_length e) (uca_read e)
    (uca_memcmp e) (uca_kind e) (uca_strlen e).

Definition uca_blocks e a b f := named_blocks (uca_body e) "uni" "str" a b f.

Definition uca_layout : list local_slot :=
  [("kind", it_layout i32); ("data_byte", void*); ("len1", it_layout u64);
   ("len2", it_layout u64); ("len", it_layout u64); ("cmp", it_layout i32);
   ("data", void*); ("i", it_layout i64); ("chr", it_layout u32)].

Lemma uca_unique e : NoDup (f_local_vars (uca_body e)).*1.
Proof. by apply (bool_decide_unpack _); vm_compute. Qed.

Lemma uca_order e : f_local_vars (uca_body e) ≡ₚ uca_layout.
Proof. by apply (bool_decide_unpack _); vm_compute. Qed.

Ltac uca_go :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition uca_byte_slots f :=
    (f "data_byte" ↦|void*| ∗ f "len1" ↦|it_layout u64| ∗ f "len2" ↦|it_layout u64| ∗
      f "len" ↦|it_layout u64| ∗ f "cmp" ↦|it_layout i32|)%I.

  Definition uca_wide_slots f :=
    (f "data" ↦|void*| ∗ f "i" ↦|it_layout i64| ∗ f "chr" ↦|it_layout u32|)%I.

  Definition uca_stack f :=
    (f "kind" ↦|it_layout i32| ∗ uca_byte_slots f ∗ uca_wide_slots f)%I.

  Lemma uca_allocate f e : named_cells f (f_local_vars (uca_body e)) ⊣⊢ uca_stack f.
  Proof.
    rewrite (named_cells_permute _ _ _ (uca_order e)) /uca_layout /named_cells
      !big_sepL_cons big_sepL_nil /uca_stack /uca_byte_slots /uca_wide_slots /=.
    by rewrite !assoc right_id.
  Qed.

  Definition uca_post a b f Φ v := (a ↦|void*| ∗ b ↦|void*| ∗ uca_stack f ∗ Φ v)%I.

  Lemma wp_uca_frame api e p q Φ :
    fntbl_entry api (uca_body e) -∗
    (∀ a b f, pointer_word a p -∗ pointer_word b q -∗ uca_stack f -∗
       WPs Goto "#0" {{ uca_blocks e a b f, uca_post a b f Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Hnext".
    iApply (wp_named_pair _ "uni" "str" with "Hapi"); [done|apply uca_unique|].
    iIntros (a b f Ha Hb) "Ha Hb Hstack".
    iEval (rewrite uca_allocate) in "Hstack".
    iPoseProof ("Hnext" $! a b f with "[$Ha] [$Hb] Hstack") as "Hrun"; [done|done|].
    iApply (wps_wand with "Hrun"). iIntros (v) "(Ha & Hb & Hstack & Hout)".
    rewrite uca_allocate. by iFrame.
  Qed.
End Frame.
