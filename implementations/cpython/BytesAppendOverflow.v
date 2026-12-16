From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck MemoryGC
  GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap InitReserve TupleReserve
  ASCIIMask ObjectDrop ObjectRelease BytesNewFrame BytesNewRow BytesRelease
  BytesReallocFrame ByteArrayConcatFrame BytesConcatFrame BytesConcatClear BytesConcatViews
  BytesAppendFrame BytesAppendSpan BytesAppendRecord.

Local Open Scope Z_scope.

Section Overflow.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable thread interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool thread interp cls mt).
  Local Notation recovery := (recovered env c pool thread interp cls mt).
  Implicit Types (xs ys : list byte) (C : iProp Σ).

  (* This failure precedes resize. The old object still owns all of
     its cells and gets its last decrement after releasing the export. *)
  Theorem wp_PyBytes_Concat_too_large api e a get_size de pv p q flags xs ys C state :
    bn_runtime (br_new a) = reserve_runtime pool ->
    Z.of_nat (length xs + length ys) > max_int i64 ->
    ip_entries api e a get_size -∗
    recovery_entries env c pool (ac_oom (bc_buffers e)) -∗
    release_services (aligned_ticket token) (bc_dec e) (bn_runtime (br_new a)) de -∗
    object_slots (bn_type (br_new a)) (re_slot de) (re_free de) -∗
    pointer_word pv p -∗ bc_result token (br_new a) p xs -∗
    type_flags (bn_type (br_new a)) flags -∗ ip_input e q ys C -∗ heap state None -∗
    WP call_pair api pv q {{ _,
      pointer_word pv NULL_loc ∗ type_flags (bn_type (br_new a)) flags ∗ C ∗
      object_slots (bn_type (br_new a)) (re_slot de) (re_free de) ∗ recovery state }}.
  Proof.
    iIntros (Hrt Hlarge) "Hcode Hoom Hrelease Hslots Hp Hold Hflags Hinput Hheap".
    iApply (wp_ip_private with "Hcode Hp Hold Hflags Hinput").
    iIntros (view) "Hp [Hrecord Hdata] Hflags Hspan".
    rewrite /ip_operation bool_decide_eq_true_2; last done.
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hheap") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[_ Herr]".
    iApply (ip_close_span with "Hspan"). iIntros "HC". iExists p. iFrame "Hp".
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Hrecord" as "((_ & #Hb & _) & _)".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[aid Ha].
    rewrite /bc_clear bool_decide_false; last by intros ->. iFrame "Hb". iIntros "Hp".
    iDestruct (lend_tracer_pending with "Herr") as "[Htrace Hrestore]".
    iEval (rewrite -Hrt) in "Htrace".
    iPoseProof (wp_release_private_bytes with "Hrelease [$Htrace $Hslots] [$Hrecord Hdata]") as "Hdrop".
    { iExists (scan_bytes xs). iFrame. by rewrite /scan_bytes length_fmap. }
    iApply (wp_wand with "Hdrop"). iIntros (v) "[Htrace Hslots]". iFrame.
    iApply "Hrestore". by rewrite -Hrt.
  Qed.
End Overflow.
