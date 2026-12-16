From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Memory ObjectInit.
From SnakeEyes.CPython Require Import BufferStorage MemoryGC Increment GCReference GCHeader
  InitFrame InitVar InitWrapper InitStorage ObjectNewBody.

Local Open Scope Z_scope.

Section Memory.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Q : loc -> iProp Σ).

  (* Both entry points use an uninitialized object-domain allocation.
     Record its exact extent, even if rounding adds unused tail bytes. *)
  Definition object_tail p n size :=
    (⌜has_layout_loc p void*⌝ ∗ loc_in_bounds p (Z.to_nat size) ∗
      token ObjectDomain p (Z.to_nat size) ∗
      byte_block (p +ₗ header c_target n) (Z.to_nat size - header_bytes n))%I.

  Lemma open_new_block p n size data :
    header c_target n ≤ size -> Z.of_nat (length data) = size ->
    owned_block (aligned_ticket token) ObjectDomain p data -∗
    blank_header p n ∗ object_tail p n size.
  Proof.
    iIntros (Hsize <-) "[[%Hp Htoken] Hdata]".
    have Hlen : (header_bytes n ≤ length data)%nat by rewrite /header_bytes; lia.
    iDestruct (heap_mapsto_loc_in_bounds with "Hdata") as "#Hb".
    iDestruct (open_instance token p n data Hlen with "[Htoken Hdata]") as
      "[$ [Htoken Htail]]"; first by iFrame.
    rewrite /object_tail Nat2Z.id. iFrame "Hb". iSplit; first done.
    have Htotal : (header_bytes n + (length data - header_bytes n))%nat = length data by lia.
    iEval (rewrite /payload length_drop -/(header_bytes n) Htotal) in "Htoken".
    iFrame "Htoken". iExists (payload c_target n data). iFrame.
    by rewrite /payload length_drop.
  Qed.

  Definition new_block_owner p t n size :=
    (written_header p t n ∗ object_tail p n size)%I.

  Definition new_block_paths e t i size Q :=
    ((WP Call (Val (report_oom (on_init e))) []
        {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗ Q NULL_loc }}) ∧
      (∃ refs, low_count t refs ∗ tracer_disabled (runtime_global (header_code (on_init e))) ∗
        (∀ p, ⌜p ≠ NULL_loc⌝ -∗ new_block_owner p t (item_count i) size -∗
          low_count t (incremented refs) -∗ tracer_disabled (runtime_global (header_code (on_init e))) -∗
          Q p)))%I.

  Lemma object_malloc_request e t i size Q v :
    has_count i -> header c_target (item_count i) ≤ size -> val_to_Z v u64 = Some size ->
    init_entries (on_init e) i -∗ malloc_api (aligned_ticket token) ObjectDomain (on_malloc e) -∗
    new_block_paths e t i size Q -∗ object_new_size e t i Q v.
  Proof.
    iIntros (Hi Hhead Hv) "Hinit #Hmalloc Hpaths". iSplit; first by iPureIntro; eexists.
    iApply (wp_wand with "(Hmalloc [//])").
    iIntros (r) "(%p & %Hr & [->|Halloc])".
    - iExists NULL_loc. iSplit; first done.
      rewrite /init_request decide_True; last done. by iDestruct "Hpaths" as "[$ _]".
    - iDestruct "Halloc" as (data [Hnz [_ [Hlen _]]]) "Hblock".
      iDestruct (open_new_block _ _ _ _ Hhead Hlen with "Hblock") as "[Hblank Htail]".
      iDestruct "Hpaths" as "[_ (%refs & Hrefs & Htrace & Hnext)]".
      iExists p. iSplit; first done. rewrite /init_request decide_False; last done.
      iSplit.
      { iDestruct "Hblank" as "([#Hb _] & _)". iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iPoseProof (wp_init_worker _ _ _ _ _ Hi with "Hinit Hblank Hrefs Htrace") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (u) "(Hhead & Hrefs & Htrace)".
      by iApply ("Hnext" with "[] [$Hhead $Htail] Hrefs Htrace").
  Qed.
End Memory.
