From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells Probe SequenceCheck Payload
  GCHeader InitVar ObjectDropType SizeWord Increment CountWord BytesViewGuard
  BytesReallocFrame BytesReallocGuard BytesReallocChecked BytesReallocMeasure BytesReallocChoose.
Require SnakeEyes.CPython.BytesViewCode SnakeEyes.CPython.TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition br_entries e api get_size :=
    (fntbl_entry api (br_body e) ∗
      fntbl_entry (br_type e) BytesViewCode.impl_Py_TYPE ∗
      fntbl_entry (br_feature e) BytesViewCode.impl_PyType_HasFeature ∗
      fntbl_entry (br_size e) (BytesViewCode.impl_PyBytes_GET_SIZE get_size) ∗
      fntbl_entry get_size BytesViewCode.impl_Py_SIZE)%I.

  Lemma br_reads e api get_size p t old :
    br_entries e api get_size -∗
    br_check e api p t (type_word p t) ∗
    reads_size (size_word p old) (call_ptr (br_size e) p) old.
  Proof.
    iIntros "(#Hfn & #Htype & #Hflag & #Hcache & #Hsize)".
    iPoseProof (wp_Py_TYPE_word _ p t with "Htype") as "#Hty".
    iPoseProof (wp_Py_SIZE_word _ p old with "Hsize") as "#Hlen".
    iSplit; first by iFrame "#".
    by iApply (read_cached_from "self" with "Hlen Hcache").
  Qed.

  Theorem wp_br_same_words e api get_size pv iv n p t flags :
    val_to_Z iv i64 = Some n -> bytes_flag flags = true -> 0 ≤ n ->
    br_entries e api get_size -∗ pointer_word pv p -∗
    type_word p t -∗ type_flags t flags -∗ size_word p n -∗
    WP call_index api pv iv {{ r, ⌜r = i2v 0 i32⌝ ∗ pointer_word pv p ∗
      type_word p t ∗ type_flags t flags ∗ size_word p n }}.
  Proof.
    iIntros (Hi Htype Hn) "Hentries Hp Htype Hflags Hsize".
    iDestruct (br_reads _ _ _ p t n with "Hentries") as "[Hcheck Hread]".
    by iApply (wp_br_same _ _ _ _ _ _ _ _ _ _ Hi Htype Hn
      with "Hcheck Hread Hp Htype Hflags Hsize").
  Qed.

  Lemma wp_br_change e api get_size pv iv n p t flags old Φ :
    val_to_Z iv i64 = Some n -> bytes_flag flags = true -> 0 ≤ n -> old ≠ n ->
    br_entries e api get_size -∗ pointer_word pv p -∗
    type_word p t -∗ type_flags t flags -∗ size_word p old -∗
    (∀ s, br_saved s pv n p old -∗ pointer_word pv p -∗
      type_word p t -∗ type_flags t flags -∗ size_word p old -∗
      WPs Goto (br_choose old n) {{ br_blocks e s, br_post s Φ }}) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn Hne) "Hentries Hp Htype Hflags Hsize Hnext".
    iDestruct (br_reads _ _ _ p t old with "Hentries") as "[Hcheck Hread]".
    iApply (wp_br_measured _ _ _ _ _ _ _ _ _ _ _ _ Hi Htype Hn
      with "Hcheck Hread Hp Htype Hflags Hsize").
    iIntros (s) "Hs Hp Htype Hflags Hsize".
    rewrite /br_measure_target bool_decide_eq_false_2; last done.
    iApply (wps_br_choose with "Hs"). iIntros "Hs".
    by iApply ("Hnext" with "Hs Hp Htype Hflags Hsize").
  Qed.

  Theorem wp_br_positive e api get_size pv iv n p t flags old refs Φ :
    val_to_Z iv i64 = Some n -> bytes_flag flags = true ->
    0 < n -> 0 < old -> old ≠ n ->
    br_entries e api get_size -∗ fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    pointer_word pv p -∗ type_word p t -∗ type_flags t flags -∗ size_word p old -∗
    low_count p refs -∗ upper_half p -∗
    (∀ s, br_saved s pv n p old -∗ pointer_word pv p -∗
      type_word p t -∗ type_flags t flags -∗ size_word p old -∗
      low_count p refs -∗ upper_half p -∗
      WPs Goto (br_positive refs) {{ br_blocks e s, br_post s Φ }}) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn Hold Hne) "Hentries Hcount Hp Htype Hflags Hsize Hlo Hhi Hnext".
    iApply (wp_br_change _ _ _ _ _ _ _ _ _ _ _ Hi Htype ltac:(lia) Hne
      with "Hentries Hp Htype Hflags Hsize").
    iIntros (s) "Hs Hp Htype Hflags Hsize".
    rewrite /br_choose !bool_decide_eq_false_2; try lia.
    iApply (wps_br_count with "Hcount Hs Hlo Hhi"). iIntros "Hs Hlo Hhi".
    by iApply ("Hnext" with "Hs Hp Htype Hflags Hsize Hlo Hhi").
  Qed.
End Dispatch.
