From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Ternary.
From SnakeEyes.CPython Require Import Increment CountWord GCHeader GCType GCNewFrame GCNew
  GCLinks GCTrackFrame CapsuleCheck CapsuleInit CapsuleNew CapsuleMemory.
From SnakeEyes.Examples.Capsules Require Import Code.

Section Heap.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : capsule_service.
  Variable g : gc_new_env.
  Local Notation ty := (cap_base e).
  Implicit Types (R : loc -> iProp Σ) (F : iProp Σ).

  Definition capsule_request R p : iProp Σ :=
    (capsule_blank p ∗ gc_fresh p ∗ capsule_ticket token p ∗ R p)%I.

  Definition capsule_object p : iProp Σ :=
    (type_word p ty ∗ low_count p 1 ∗ upper_half p ∗ gc_fresh p ∗ capsule_ticket token p)%I.

  Definition capsule_result flags payload name destructor R F v : iProp Σ :=
    (gc_type_data g ty flags 64 ∗
      ((⌜v = val_of_loc NULL_loc⌝ ∗ F) ∨ ∃ p, ⌜v = val_of_loc p ∧ p.2 ≠ 0⌝ ∗
        capsule_fields p payload name destructor ∗ capsule_object p ∗ R p))%I.

  (* The same type object supplies the layout, receives the class
     increment and is installed into the new object's header. *)
  Theorem wp_capsule_gc api msg alloc flags payload name destructor R F :
    plain_gc_flags flags ->
    fntbl_entry api (cap_new e msg alloc) -∗ loc_in_bounds payload 0 -∗
    gc_new_entries g alloc -∗ gc_type_data g ty flags 64 -∗
    gc_allocator g ty 64 (capsule_request R) F -∗
    WP call_three api payload (val_of_loc name) destructor
      {{ capsule_result flags payload name destructor R F }}.
  Proof.
    iIntros (Hflags) "Hapi #Hp Halloc Htype Hsource".
    iPoseProof (wp__PyObject_GC_New_full g alloc ty flags 64 _ _ Hflags ltac:(done)
      with "Halloc Htype Hsource") as "H".
    iPoseProof (wp_PyCapsule_New e api msg alloc payload name destructor
      (λ p, ⌜p.2 ≠ 0⌝ ∗ gc_type_data g ty flags 64 ∗ capsule_object p ∗ R p)%I
      (gc_type_data g ty flags 64 ∗ F)%I with "Hapi Hp [H]") as "Hcall".
    { iApply (wp_wand with "H"). iIntros (r) "[Hdata [[-> HF]|Hok]]".
      - iLeft. by iFrame.
      - iDestruct "Hok" as (p) "(-> & %Hnz & Hty & Hlo & Hhi & Hblank & Hgc & Hticket & HR)".
        iRight. iExists p. by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (r) "[[-> [Htype HF]]|Hok]".
    - iFrame "Htype". iLeft. by iFrame.
    - iDestruct "Hok" as (p) "(-> & Hfields & %Hnz & Htype & Hobj & HR)".
      iFrame "Htype". iRight. iExists p. by iFrame.
  Qed.

  Theorem wp_client_capsule client api msg alloc flags payload name destructor R F :
    plain_gc_flags flags ->
    fntbl_entry client (impl_client_capsule api) -∗
    fntbl_entry api (cap_new e msg alloc) -∗ loc_in_bounds payload 0 -∗
    gc_new_entries g alloc -∗ gc_type_data g ty flags 64 -∗
    gc_allocator g ty 64 (capsule_request R) F -∗
    WP call_three client payload (val_of_loc name) destructor
      {{ capsule_result flags payload name destructor R F }}.
  Proof.
    iIntros (Hflags) "Hfn Hapi Hp Halloc Hdata Hsource".
    iApply (wp_forward_three _ _ PtrOp with "Hfn"); [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    by iApply (wp_capsule_gc _ _ _ _ _ _ _ _ _ Hflags with "Hapi Hp Halloc Hdata Hsource").
  Qed.
End Heap.
