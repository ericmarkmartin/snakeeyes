From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Thread CFunctionStorage GCNewFrame GCNew GCFunction
  GCLinks GCInterpreter GCTrackFrame GCAllocCode GCAllocRaw GCMalloc GCAllocFrame GCAlloc
  GCLinkControls GCScheduling GCLinkFrame GCLink.

Local Open Scope Z_scope.

Section Link.
  Context `{!refinedcG Σ}.
  Implicit Types (Q F : iProp Σ) (R : loc -> iProp Σ).

  Lemma gc_allocator_frame g tp n Q R R' F F' :
    gc_allocator g tp n R F -∗ Q -∗ (∀ p, Q -∗ R p -∗ R' p) -∗ (Q -∗ F -∗ F') -∗
    gc_allocator g tp n R' F'.
  Proof.
    iIntros "Halloc HQ Hsuccess Hfailure" (u v Hu Hv).
    iPoseProof ("Halloc" $! u v with "[] []") as "Hcall"; [done|done|].
    iApply (wp_wand with "Hcall"). iIntros (r) "[[-> HF]|Hblock]".
    - iLeft. iSplit; first done. by iApply ("Hfailure" with "HQ HF").
    - iDestruct "Hblock" as (p) "(-> & %Hnz & Htype & Hcount & HR)".
      iRight. iExists p. iSplit; first done. iSplit; first done.
      iFrame "Htype Hcount". by iApply ("Hsuccess" with "HQ HR").
  Qed.

  (* The raw allocator gives one aligned contiguous range. It may
     fail, in which case _PyErr_NoMemory is called on this thread. *)
  Definition storage_malloc a e t interp bytes words R F : iProp Σ :=
    (∀ size, ⌜val_to_Z size u64 = Some (16 + bytes)%Z⌝ -∗
      WP Call (Val (object_malloc a)) [Val size] {{ r,
        (⌜val_to_loc r = Some NULL_loc⌝ ∗
          WP call_ptr (report_no_memory a) t {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ F }}) ∨
        ∃ mem n threshold enabled, ⌜val_to_loc r = Some mem ∧ (n + 1)%Z ∈ i32⌝ ∗
          word_array mem words ∗
          gc_controls (interpreter_gc interp) n threshold enabled ∗
          scheduler_service e (interpreter_gc interp) t
            (gc_controls (interpreter_gc interp) (n + 1) threshold enabled -∗ R (gc_object mem))
            (check_collection (n + 1) threshold enabled)
      }})%I.

  Definition method_malloc a e t interp k := storage_malloc a e t interp (function_size k) (method_words k).

  Definition linked_fields c t interp k R p : iProp Σ :=
    (thread_cell (thread_tls c) t ∗ interpreter_field t interp ∗
      blank_fields p ∗ class_field k p None ∗ gc_fresh p ∗ R p)%I.

  Definition linked_failure c t interp F : iProp Σ :=
    (thread_cell (thread_tls c) t ∗ interpreter_field t interp ∗ F)%I.

  (* The control path is independent of the concrete payload. The
     layout proof supplies a view of one contiguous allocation, and
     the caller chooses how to package the initialized GC links. *)
  Theorem wp_gc_alloc_storage a c e g tp t interp bytes words fields R S F :
    ¬ (bytes > max_int i64 - 16)%Z ->
    (∀ mem, word_array mem words -∗
      prefix_space (gc_object mem) ∗ raw_block fields (gc_object mem)) -∗
    allocator_entries a c g -∗ link_entries a c e -∗
    loc_in_bounds interp (ly_size struct__is) -∗
    thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗
    storage_malloc a e t interp bytes words R F -∗
    (∀ p, thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗
      fields p -∗ gc_fresh p -∗ R p -∗ S p) -∗
    gc_allocator g tp bytes S (linked_failure c t interp F).
  Proof.
    iIntros (Hsmall) "Hlayout Halloc Hlink #Hbound Htls Hfield Hmalloc Hclose".
    iApply (wp_gc_alloc with "Halloc Htls").
    rewrite /allocator_service decide_False; last done.
    iIntros (size Hsize). iPoseProof ("Hmalloc" $! size with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "[[%Hr Hoom]|Hblock]".
    - iExists NULL_loc. iSplit; first done. iLeft. iSplit; first done.
      iIntros "Htls". iApply (wp_wand with "Hoom"). iIntros (v) "[-> HF]". by iFrame.
    - iDestruct "Hblock" as (mem n threshold enabled [Hr Hinc]) "(Hwords & Hctrl & Hschedule)".
      iDestruct ("Hlayout" with "Hwords") as "[Hprefix Hblock]".
      iExists mem. iSplit; first done. iRight. iExists (gc_object mem).
      iSplit; first by rewrite gc_head_object. iFrame "Hprefix". iIntros "Htls Hprefix".
      iPoseProof (wp__PyObject_GC_Link _ _ _ _ _ _ _ _ _ _ Hinc
        with "Hlink Hbound Htls Hfield Hprefix Hctrl Hschedule") as "Hcall".
      iApply (wp_wand with "Hcall").
      iIntros (v) "(Htls & Hfield & Hfresh & Hctrl & Hrestore)".
      iDestruct ("Hrestore" with "Hctrl") as "HR".
      iDestruct "Hblock" as "(%Hnz & Htype & Hcount & Hfields)".
      iSplit; first done. iFrame "Htype Hcount".
      by iApply ("Hclose" with "Htls Hfield Hfields Hfresh HR").
  Qed.

  Theorem wp_gc_alloc_method a c e g tp t interp k R F :
    allocator_entries a c g -∗ link_entries a c e -∗
    loc_in_bounds interp (ly_size struct__is) -∗
    thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗
    method_malloc a e t interp k R F -∗
    gc_allocator g tp (function_size k)
      (linked_fields c t interp k R) (linked_failure c t interp F).
  Proof.
    iIntros "Halloc Hlink Hbound Htls Hfield Hmalloc".
    iApply (wp_gc_alloc_storage _ _ _ _ _ _ _ _ (method_words k)
      (λ p, blank_fields p ∗ class_field k p None)%I with "[] Halloc Hlink Hbound Htls Hfield Hmalloc").
    - by destruct k.
    - iIntros (mem). by iApply function_memory.
    - iIntros (p) "Htls Hfield [Hblank Hcls] Hfresh HR". by iFrame.
  Qed.
End Link.
