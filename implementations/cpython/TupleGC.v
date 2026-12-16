From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage TypeInfo ObjectInit.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import Increment GCReference GCType GCHeader GCNewFrame
  GCTrackFrame Thread GCAllocFrame GCAlloc GenericSize InitFrame InitVar GCNewVar
  GCNewVarStorage ListNewObject ReservePool TupleLimit TupleAlloc TupleSupply TupleTracking.

Local Open Scope Z_scope.

Definition tuple_layout := InstanceLayout 24 8 16 0.

Lemma tuple_extent n : padded 8 (extent tuple_layout n) = tuple_bytes n.
Proof. change ((24 + 8*n + (8-1))/8*8 = 24+8*n). lia. Qed.

Lemma tuple_fits n : 0 ≤ n ≤ tuple_limit -> variable_fits tuple_layout n.
Proof.
  intros [Hpos Hfit]. apply tuple_limit_iff in Hfit.
  rewrite /variable_fits. split; first done. split; first done. split; done.
Qed.

Section Storage.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation shell := (tuple_shell reserve ptr outside effects).
  Local Notation blank := (tuple_blank ptr outside reserve effects).
  Local Notation failed := (tuple_failure reserve effects).
  Implicit Types (w : sequence_world Id) (n : Z).

  Definition tuple_metadata d flags :=
    (collector_flags (ptr cls) flags ∗ instance_extent (ptr cls) tuple_layout ∗
      tracer_disabled (runtime_global (header_code (gv_init d))))%I.

  Definition tuple_gc_body d flags a w n p :=
    (size_space p ∗ (tuple_metadata d flags -∗ shell a w n p))%I.

  Definition tuple_gc_failure d flags w :=
    (variable_type d (ptr cls) flags tuple_layout -∗ failed w)%I.

  (* gc_alloc checks its sixteen-byte preheader separately from the
     body-size guard in tuple_alloc. The service includes that failure
     path even after tuple_alloc has accepted the element count. *)
  Definition tuple_gc_service e a iv w n :=
    (∃ d flags alloc c t, ⌜tu_type e = ptr cls ∧ plain_gc_flags flags⌝ ∗
      variable_entries d (tu_gc e) iv n ∗ variable_type d (ptr cls) flags tuple_layout ∗
      allocator_entries alloc c (gv_gc d) ∗ thread_cell (thread_tls c) t ∗
      allocator_service alloc c t (tuple_bytes n) (tuple_gc_body d flags a w n)
        (tuple_gc_failure d flags w))%I.

  Theorem wp_tuple_gc e a iv w n :
    val_to_Z iv i64 = Some n -> 0 ≤ n ≤ tuple_limit ->
    tuple_gc_service e a iv w n -∗
    WP call_index (tu_gc e) (tu_type e) iv {{ list_allocation (failed w) (blank a w n) }}.
  Proof.
    iIntros (Hi Hrange) "Hservice".
    iDestruct "Hservice" as (d flags alloc c t [Hcls Hplain])
      "(Hvar & Htype & Halloc & Htls & Hservice)".
    rewrite Hcls.
    iPoseProof (wp_gc_alloc alloc c (gv_gc d) (ptr cls) t _ _ _
      with "Halloc Htls Hservice") as "Hmemory".
    iEval (rewrite -tuple_extent) in "Hmemory".
    iPoseProof (wp__PyObject_GC_NewVar d (tu_gc e) (ptr cls) iv n flags tuple_layout
      (λ p, tuple_metadata d flags -∗ shell a w n p)%I (tuple_gc_failure d flags w)
      Hi (tuple_fits n Hrange) Hplain with "Hvar Htype Hmemory") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Htype Hresult]".
    iDestruct "Hresult" as (p ->) "[Htest Hresult]".
    iExists p. iFrame "Htest". iSplit; first done.
    destruct (decide (p = NULL_loc)); first by iApply "Hresult".
    iDestruct "Htype" as "(Hflags & Hextent & Hsat & Htrace)".
    iDestruct "Hresult" as "[Hheader Hshell]".
    iApply (tuple_blank_from_shell with "[Hshell Hflags Hextent Htrace] Hsat Hheader").
    by iApply ("Hshell" with "[$Hflags $Hextent $Htrace]").
  Qed.
End Storage.
