From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import NamedLocals NamedSize ReserveCells IntegerCell UnicodeUTF8EqualCode.

Local Open Scope string_scope.
Local Open Scope list_scope.

Record ue_symbols := UESymbols {
  ue_ascii : loc; ue_data : loc; ue_length : loc; ue_kind : loc;
  ue_view : loc; ue_cached_length : loc; ue_read : loc;
  ue_surrogate : loc; ue_memcmp : loc
}.

Definition ue_body e :=
  impl_PyUnicode_EqualToUTF8AndSize (ue_data e) (ue_length e) (ue_ascii e)
    (ue_read e) (ue_view e) (ue_cached_length e) (ue_surrogate e)
    (ue_memcmp e) (ue_kind e).

Definition ue_blocks e a b c f :=
  named_sized_blocks (ue_body e) "unicode" "str" "size" a b c f.

Definition ue_layout : list local_slot :=
  [("ascii_length", it_layout i64); ("cache_length", it_layout i64);
   ("len", it_layout i64); ("kind", it_layout i32); ("data", void*);
   ("i", it_layout i64); ("ch", it_layout u32); ("s", void*); ("ends", void*)].

Lemma ue_unique e : NoDup (f_local_vars (ue_body e)).*1.
Proof. by apply (bool_decide_unpack _); vm_compute. Qed.

Lemma ue_order e : f_local_vars (ue_body e) ≡ₚ ue_layout.
Proof. by apply (bool_decide_unpack _); vm_compute. Qed.

Ltac ue_go :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition ue_loop_slots f :=
    (f "kind" ↦|it_layout i32| ∗ f "data" ↦|void*| ∗
      f "i" ↦|it_layout i64| ∗ f "ch" ↦|it_layout u32| ∗
      f "s" ↦|void*| ∗ f "ends" ↦|void*|)%I.

  Definition ue_stack f :=
    (f "ascii_length" ↦|it_layout i64| ∗ f "cache_length" ↦|it_layout i64| ∗
      f "len" ↦|it_layout i64| ∗ ue_loop_slots f)%I.

  Lemma ue_allocate f e : named_cells f (f_local_vars (ue_body e)) ⊣⊢ ue_stack f.
  Proof.
    rewrite (named_cells_permute _ _ _ (ue_order e)) /ue_layout /named_cells
      !big_sepL_cons big_sepL_nil /ue_stack /ue_loop_slots /=.
    by rewrite !assoc right_id.
  Qed.

  Definition ue_post a b c f Φ v :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|it_layout i64| ∗ ue_stack f ∗ Φ v)%I.

  Lemma wp_ue_frame api e p q i n Φ :
    val_to_Z i i64 = Some n -> fntbl_entry api (ue_body e) -∗
    (∀ a b c f, pointer_word a p -∗ pointer_word b q -∗ integer_field c i64 n -∗ ue_stack f -∗
       WPs Goto "#0" {{ ue_blocks e a b c f, ue_post a b c f Φ }}) -∗
    WP sized_expr api (p,q,i) {{ Φ }}.
  Proof.
    iIntros (Hi) "Hapi Hnext".
    iApply (wp_named_sized _ "unicode" "str" "size" (it_layout i64) with "Hapi");
      [done|apply ue_unique|exact (val_to_Z_length _ _ _ Hi)|].
    iIntros (a b c f Ha Hb Hc) "Ha Hb Hc Hstack".
    iEval (rewrite ue_allocate) in "Hstack".
    iPoseProof ("Hnext" $! a b c f with "[$Ha] [$Hb] [Hc] Hstack") as "Hrun"; [done|done| |].
    { iSplit; first done. iExists i. by iFrame. }
    iApply (wps_wand with "Hrun"). iIntros (v) "(Ha & Hb & Hc & Hstack & Hout)".
    rewrite ue_allocate. by iFrame.
  Qed.
End Frame.
