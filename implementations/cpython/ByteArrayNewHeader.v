From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory.
From SnakeEyes.CPython Require Import GCType GCHeader GCReference Increment InitFrame
  MemoryGC ObjectNewBody ObjectNewMemory ObjectNew BytesNewCopy
  ByteArrayNewFrame ByteArrayNewStorage ByteArrayNewAllocate ByteArrayNewRow ByteArrayNew.

Local Open Scope Z_scope.

Definition array_rt e := runtime_global (header_code (an_init e)).

Section Header.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ) (q : Qp) (data : option (list byte)).

  Definition array_header_entries e :=
    (fixed_new_entries (an_object e) (an_new e) ∗
      malloc_api (aligned_ticket token) ObjectDomain (on_malloc (an_object e)))%I.

  Definition array_owned e p := array_object token p (an_type e).

  Definition array_install e p n data Φ :=
    ((if decide (n = 0%nat) then emp else
        array_owned e p -∗ array_remaining p -∗ array_abort e p Φ) ∧
      (array_owned e p -∗ array_row token p n data -∗ Φ (val_of_loc p)))%I.

  (* The first allocation uses the object domain and the traced
     fixed-size initialization protocol. The second one uses PyMem.
     Its failure continuation receives precisely the partial object. *)
  Definition array_prepare e n data Φ :=
    (if bool_decide (Z.of_nat n = max_int i64)
     then WP Call (Val (an_oom e)) [] {{ Φ }}
     else basic_size (an_type e) 56 ∗
      (basic_size (an_type e) 56 -∗
        ((WP Call (Val (an_oom e)) []
           {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗ Φ (val_of_loc NULL_loc) }}) ∧
         (∃ refs, low_count (an_type e) refs ∗ tracer_disabled (array_rt e) ∗
           ∀ p, ⌜p ≠ NULL_loc⌝ -∗ low_count (an_type e) (incremented refs) -∗
             tracer_disabled (array_rt e) -∗ array_install e p n data Φ))))%I.

  Theorem wp_PyByteArray_FromStringAndSize e api src q v n data Φ :
    val_to_Z v i64 = Some (Z.of_nat n) ->
    array_constructor token e api data -∗ array_header_entries e -∗
    bytes_argument src q n data -∗ array_prepare e n data Φ -∗
    WP call_index api src v {{ array_out src q n data Φ }}.
  Proof.
    iIntros (Hv) "Hcode [Hnew Hmalloc] Hsrc Hpaths".
    iApply (wp_array_constructor _ _ _ _ _ _ _ _ _ Hv with "Hcode Hsrc").
    rewrite /array_prepare. destruct (bool_decide (Z.of_nat n = max_int i64)); first done.
    iDestruct "Hpaths" as "[Hsize Hpaths]".
    iApply (wp__PyObject_New token _ _ _ 56 _ with "Hnew Hmalloc Hsize"); [lia|done|].
    iIntros "Hsize". iSpecialize ("Hpaths" with "Hsize"). iSplit.
    - iDestruct "Hpaths" as "[Hoom _]". by rewrite /array_header_post decide_True.
    - iDestruct "Hpaths" as "[_ (%refs & Htype & Htrace & Hnext)]".
      iExists refs. iFrame "Htype Htrace". iIntros (p Hnz) "Howner Htype Htrace".
      iSpecialize ("Hnext" $! p with "[//] Htype Htrace").
      iDestruct (open_new_array with "Howner") as "[Howner (#Hp & Hrest & Hdata)]".
      rewrite /array_header_post decide_False; last done. iFrame "Hp Hdata". iSplit.
      + iDestruct "Hnext" as "[Hfail _]". destruct (decide (n = 0%nat)); first done.
        by iApply ("Hfail" with "Howner Hrest").
      + iDestruct "Hnext" as "[_ Hnext]". iFrame "Hrest". by iApply "Hnext".
  Qed.
End Header.
