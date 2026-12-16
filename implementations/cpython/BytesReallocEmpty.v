From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Unary Indexed.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen ReferenceTemps
  GCHeader InitVar Increment SequenceCheck BytesViewGuard BytesNewFrame BytesNewStatics
  BytesNewEmpty BytesNewMemory BytesNewAllocate BytesNewSize BytesReallocFrame
  BytesReallocGuard BytesReallocChoose BytesReallocDispatch BytesReallocDrop
  BytesReallocSize BytesReallocFresh.
Require SnakeEyes.CPython.BytesNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Empty.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* Resizing to zero installs the empty singleton first, then releases
     the old object. There is no read of the slot after the release. *)
  Theorem wp_br_to_empty e api get_size pv iv p t flags old Φ :
    val_to_Z iv i64 = Some 0 -> bytes_flag flags = true -> 0 < old ->
    br_entries e api get_size -∗
    fntbl_entry (bn_empty (br_new e)) (BytesNewCode.impl_bytes_get_empty (bn_runtime (br_new e))) -∗
    loc_in_bounds (bn_runtime (br_new e)) (ly_size BytesNewCode.struct_runtime) -∗
    pointer_word pv p -∗ type_word p t -∗ type_flags t flags -∗ size_word p old -∗
    (pointer_word pv (bytes_empty (bn_runtime (br_new e))) -∗ type_word p t -∗
      type_flags t flags -∗ size_word p old -∗ WP call_ptr (br_dec e) p {{ _, Φ (i2v 0 i32) }}) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hold) "Hentries Hempty Hrt Hp Htype Hflags Hsize Hdrop".
    iApply (wp_br_change _ _ _ _ _ _ _ _ _ old _ Hi Htype ltac:(lia) ltac:(lia)
      with "Hentries Hp Htype Hflags Hsize").
    iIntros (s) "([Ha Hb] & [%Hv Hv] & Ho & Ht) Hp Htype Hflags Hsize".
    rewrite /br_choose bool_decide_eq_false_2; last lia.
    rewrite bool_decide_eq_true_2; last done.
    br_jump. wps_bind. iPoseProof (wp_bytes_get_empty with "Hempty Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v ->).
    iPoseProof (forget_word with "Hp") as "Hp".
    iApply (wps_word with "[] Ha Hp"); first iApply read_cursor. iIntros "Ha Hp".
    iPoseProof ("Hdrop" with "Hp Htype Hflags Hsize") as "Hdrop".
    iApply (wps_release_local _ _ _ _ _ _ _ Hv with "Hv Hdrop"). iIntros "Hv Hr".
    iApply wps_return. iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_integer with "Hb") as "Hb". iPoseProof (forget_integer with "Ho") as "Ho".
    rewrite /br_post. by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_br_from_empty e api get_size pv iv n p t flags refs Err R Φ :
    val_to_Z iv i64 = Some (Z.of_nat n) -> bytes_flag flags = true -> (0 < n)%nat ->
    br_entries e api get_size -∗ bytes_size_entries token (br_new e) -∗ bytes_bounds token n -∗
    low_count (bn_type (br_new e)) refs -∗ bytes_paths (br_new e) n Err R -∗
    pointer_word pv p -∗ type_word p t -∗ type_flags t flags -∗ size_word p 0 -∗
    (type_word p t -∗ type_flags t flags -∗ size_word p 0 -∗
      br_fresh token e pv n [] refs Err R -∗ br_decrement e pv p Φ) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn) "Hentries Halloc Hbounds Hclass Hpaths Hp Htype Hflags Hsize Hnext".
    iApply (wp_br_change _ _ _ _ _ _ _ _ _ 0 _ Hi Htype ltac:(lia) ltac:(lia)
      with "Hentries Hp Htype Hflags Hsize").
    iIntros (s) "Hs Hp Htype Hflags Hsize". rewrite /br_choose bool_decide_eq_true_2; last done.
    iApply (wps_br_from_size e s false with "Hs Hp").
    iApply (br_allocate_fresh _ _ _ false _ _ _ 1%Qp [] _ _ _ _ Hn ltac:(simpl; lia)
      with "Halloc Hbounds Hclass Hpaths [] []"); [done|done|].
    iIntros "_ Hfresh". by iApply ("Hnext" with "Htype Hflags Hsize Hfresh").
  Qed.
End Empty.
