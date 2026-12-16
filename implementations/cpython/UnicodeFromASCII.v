From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Indexed Stack Branch TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UCS4Input
  UCS4Start UCS4Widen UCS4Allocate UnicodeClass UnicodeJoinText UnicodeJoinAllocate
  UnicodeSliceCode UnicodeKindFrame UnicodeFirstUnit UnicodeSpanCopy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record uka_symbols := UKASymbols {
  uka_data : loc; uka_new : loc; uka_cached : loc; uka_copy : loc
}.

Definition uka_body e :=
  impl__PyUnicode_FromASCII (uka_data e) (uka_new e) (uka_cached e) (uka_copy e).

Definition uka_blocks e a b s h := indexed_blocks (uka_body e) "buffer" "size" a b [s;h].

Section ASCII.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (xs : text).

  Definition uka_request e xs Φ :=
    (∃ R K, uj_allocate (uka_new e) (character_count xs) CompactASCII R K ∗
      ((R -∗ Φ (val_of_loc NULL_loc)) ∧
       (∀ p, K p -∗ uk_copy (uka_copy e) (uka_data e) p (native_units ByteWidth xs)
         (Φ (val_of_loc p)))))%I.

  Definition uka_work e xs Φ :=
    if decide (character_count xs = 1) then
      (∃ c, ⌜xs = [c]⌝ ∗ WP Call (Val (uka_cached e)) [Val (i2v c u8)] {{ Φ }})%I
    else uka_request e xs Φ.

  Definition uka_post a b s h Φ v :=
    (a ↦|void*| ∗ b ↦|it_layout i64| ∗ s ↦|void*| ∗ h ↦|void*| ∗ Φ v)%I.

  Lemma wps_uka_request e a b s h d q xs Φ :
    a ↦|void*| -∗ integer_field b i64 (character_count xs) -∗
    pointer_word s d -∗ h ↦|void*| -∗ d ↦{q} native_units ByteWidth xs -∗
    uka_request e xs Φ -∗
    WPs Goto "#1" {{ uka_blocks e a b s h,
      uka_post a b s h (λ v, d ↦{q} native_units ByteWidth xs ∗ Φ v)%I }}.
  Proof.
    iIntros "Ha Hb Hs Hh Hbytes (%R & %K & Hmake & Hfinish)".
    indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply (wp_cast_int _ _ (i2v 127 u32) 127); [done|done|]. iNext.
    iSpecialize ("Hmake" $! v (i2v 127 u32) with "[] []"); [done|done|].
    iApply (wp_wand with "Hmake"). iIntros (z) "Hspace".
    iApply (wps_unicode_space_left with "Hh Hspace"). iSplit.
    - iDestruct "Hfinish" as "[Hfail _]". iIntros "Hh HR". indexed_jump.
      iDestruct (forget_integer with "Hb") as "Hb". iDestruct (forget_word with "Hs") as "Hs".
      iApply wps_return. iFrame. by iApply "Hfail".
    - iDestruct "Hfinish" as "[_ Hok]". iIntros (p) "Hh HK".
      iSpecialize ("Hok" with "HK"). indexed_jump. indexed_jump. wps_bind.
      iApply (wp_uk_copy with "[] Hh Hs Hb Hbytes Hok").
      { rewrite native_length. change (unit_kind ByteWidth) with 1. rewrite Z.mul_1_l.
        iApply read_uk_byte_count. rewrite /character_count. lia. }
      iIntros (r) "Hh Hs Hb Hbytes Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (read_cursor with "Hh"). iIntros "Hh". iApply wps_return.
      iDestruct (forget_integer with "Hb") as "Hb". iDestruct (forget_word with "Hs") as "Hs".
      iDestruct (forget_word with "Hh") as "Hh". by iFrame.
  Qed.

  (* CPython passes zero to PyUnicode_New and then performs a
     zero-length copy. Only a singleton skips those calls. *)
  Theorem wp__PyUnicode_FromASCII api e d q xs Φ :
    uj_fits CompactASCII xs -> has_layout_loc d (it_layout u8) ->
    fntbl_entry api (uka_body e) -∗ d ↦{q} native_units ByteWidth xs -∗ uka_work e xs Φ -∗
    uk_call api d (character_count xs) (λ r, d ↦{q} native_units ByteWidth xs ∗ Φ r)%I.
  Proof.
    iIntros (Hfits Hd) "Hfn Hbytes Hwork". iIntros (nv Hn).
    iApply (wp_indexed_frame (uka_body e) "buffer" "size" _ _ _ _ _ eq_refl eq_refl Hn with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|s [|h [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hs & Hh & _)".
    iAssert (integer_field b i64 (character_count xs)) with "[Hb]" as "Hb".
    { iSplit; first done. iExists nv. by iFrame. }
    iApply (wps_wand _ _ _ (uka_post a b s h (λ r, d ↦{q} native_units ByteWidth xs ∗ Φ r)%I) with "[-]").
    2: { iIntros (r) "(Ha & Hb & Hs & Hh & Hout)". rewrite /indexed_post /indexed_locals /=. by iFrame. }
    indexed_jump. iApply (wps_ucs_mirror with "[$Ha] Hs"); first done. iIntros "Ha Hs".
    iDestruct (forget_word with "Ha") as "Ha". wps_bind.
    iApply (read_uk_size _ _ 1 ltac:(by right) with "Hb"). iIntros (v Hv) "Hb".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iEval (rewrite /uka_work) in "Hwork". destruct (decide (character_count xs = 1)) as [Hone|Hmany].
    - rewrite (bool_decide_eq_true_2 _ Hone). indexed_jump. iDestruct "Hwork" as (c ->) "Hcached".
      have Hc : c ∈ u8. { have H := uj_representable _ _ Hfits. by inversion H. }
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_uk_first _ _ ByteWidth _ _ _ Hd Hc with "Hs Hbytes"). iIntros "Hs Hbytes".
      iApply (wp_wand with "Hcached"). iIntros (r) "Hout".
      iDestruct (forget_integer with "Hb") as "Hb". iDestruct (forget_word with "Hs") as "Hs".
      iApply wps_return. by iFrame.
    - rewrite (bool_decide_eq_false_2 _ Hmany). indexed_jump.
      by iApply (wps_uka_request with "Ha Hb Hs Hh Hbytes Hwork").
  Qed.
End ASCII.
