From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells IntegerCell UCS4Widen
  UnicodeClass UnicodeJoinProbe UnicodeJoinSource UnicodeSliceSpan
  UnicodeTailFrame UnicodeTailRoute UnicodeTailPoints UnicodeTailLoad UnicodeTailScale.

Local Open Scope Z_scope.

Definition ut_library_call (api left right : loc) n := Call (Val api) [Val left; Val right; Val n].
Definition ut_comparison e f :=
  Call (Val (ut_compare e)) [ut_position e f; (use{PtrOp} (Val (ut_rdata f)))%E; ut_amount e f].

Section Compare.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Definition ut_library api a b bytes result P :=
    (∀ n, ⌜val_to_Z n u64 = Some bytes⌝ -∗ P -∗
      WP ut_library_call api a b n {{ v, P ∗ ∃ z, ⌜val_to_Z v i32 = Some z ∧
        bool_to_Z (bool_decide (0 = z)) = result⌝ }})%I.

  (* The callee has no access to the width tags. It compares exactly
     the two equal-width byte ranges the caller selected. *)
  Definition ut_comparable e p q x y s t P :=
    (∀ off, ⌜ut_window s t off⌝ -∗ ⌜0 < character_count t⌝ -∗
      ⌜class_kind (ui_class x) = class_kind (ui_class y)⌝ -∗ P -∗
      P ∗ loc_in_bounds (ul_start p x off) 0 ∗
      ut_library (ut_compare e) (ul_start p x off) (ui_payload q y)
        (class_kind (ui_class y) * character_count t) (ut_test s t off) P)%I.

  Definition ut_addresses f q a b off :=
    (pointer_word (ut_ldata f) a ∗ integer_field (ut_pos f) i64 off ∗
      pointer_word (ut_sub f) q ∗ pointer_word (ut_rdata f) b)%I.

  Lemma wp_ut_comparison e f q a b off width m result P Φ :
    width*off ∈ i64 -> width*m ∈ i64 -> width*m ∈ u64 ->
    loc_in_bounds (a +ₗ (width*off)%Z) 0 -∗
    uj_value P (call_ptr (ut_kind e) q) i32 width -∗ reads_size P (call_ptr (ut_length e) q) m -∗
    ut_library (ut_compare e) (a +ₗ (width*off)%Z) b (width*m) result P -∗
    ut_addresses f q a b off -∗ P -∗
    (∀ v z, ⌜val_to_Z v i32 = Some z⌝ -∗ ⌜bool_to_Z (bool_decide (0 = z)) = result⌝ -∗
      ut_addresses f q a b off -∗ P -∗ Φ v) -∗
    WP ut_comparison e f {{ Φ }}.
  Proof.
    iIntros (Hoff Hfit Hu) "Hb #Hkind Hlen Hcall (Ha & Ho & Hq & Hr) HP Hnext".
    iPoseProof (ut_data_position e f q a off width P Hoff with "Hb Hkind") as "#Hpos".
    iPoseProof (ut_count_bytes e f q m width P Hfit Hu with "Hlen Hkind") as "#Hbytes".
    rewrite /ut_comparison. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hpos" with "[$Ha $Ho $Hq $HP]"). iIntros "(Ha & Ho & Hq & HP)".
    iApply (read_cursor with "Hr"). iIntros "Hr". iApply ("Hbytes" with "[$Hq $HP]").
    iIntros (n Hn) "[Hq HP]". iApply (wp_wand with "(Hcall [] HP)"); first done.
    iIntros (v) "(HP & %z & %Hz)". destruct Hz as [Hv Hresult].
    by iApply ("Hnext" with "[] [] [$Ha $Ho $Hq $Hr] HP").
  Qed.
End Compare.
