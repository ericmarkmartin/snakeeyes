From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Construction.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields SizeDispatch Increment CountWord
  GCNewCode GCReference GCType GCNewFrame GCNew GCTrackFrame GCLinkFields
  ReserveCells ListFreelist ListNewFrame ListNewStart ListNewPop ListNewObject
  ListNewSpace ListNewServices.

Local Open Scope Z_scope.

Section Supply.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ready : W -> loc -> iProp Σ.

  Definition untracked_list e w p :=
    (object_type p (ln_type e) ∗ low_count p 1 ∗ upper_half p ∗ gc_fresh p ∗ ready w p)%I.

  (* A cached header has an initialized type and GC prefix. Reuse
     initializes its count before returning it to the constructor. *)
  Definition cached_list e w p :=
    (∃ helper rt, fntbl_entry (ln_ref e) (impl__Py_NewReference helper) ∗
      fntbl_entry helper (impl_new_reference rt) ∗ tracer_disabled rt ∗ count_space p ∗
      object_type p (ln_type e) ∗ blank_list p ∗ gc_fresh p ∗
      (tracer_disabled rt -∗ ready w p))%I.

  (* On an empty pool, the raw allocator supplies the GC prefix and
     forty bytes of object storage. It keeps its own error resources. *)
  Definition new_list_block e w :=
    (∃ d flags (extra : loc -> iProp Σ) (failure : iProp Σ),
      ⌜plain_gc_flags flags⌝ ∗ gc_new_entries d (ln_gc_new e) ∗
      gc_type_data d (ln_type e) flags 40 ∗
      gc_allocator d (ln_type e) 40 (λ p, blank_list p ∗ gc_fresh p ∗ extra p) failure ∗
      (gc_type_data d (ln_type e) flags 40 -∗
        (failure -∗ list_build_error model runtime AllocationFailed w) ∧
        (∀ p, extra p -∗ ready w p)))%I.

  Definition list_pool_supply e :=
    (□ ∀ w, runtime w None -∗ ∃ t interp k,
      ⌜k ≤ 80⌝ ∗ freelist_context (ln_tls e) t interp ∗ signed_cell (list_free_count interp) k ∗
      (freelist_context (ln_tls e) t interp -∗
        if decide (0 < k) then
          ∃ p, pointer_word (list_free_slot interp (k - 1)) p ∗
            (signed_cell (list_free_count interp) (k - 1) -∗
              pointer_word (list_free_slot interp (k - 1)) p -∗ cached_list e w p)
        else signed_cell (list_free_count interp) k -∗ new_list_block e w))%I.

  Lemma list_reserve_source e :
    list_pool_supply e -∗ list_reserve model runtime (untracked_list e) e.
  Proof.
    iIntros "#Hsupply !>" (w) "Hw".
    iDestruct ("Hsupply" with "Hw") as (t interp k Hk) "(Hctx & Hk & Hcase)".
    iExists t, interp, k. iFrame. iSplit; first done.
    iIntros "Hctx". iSpecialize ("Hcase" with "Hctx"). destruct (decide (0 < k)).
    - iDestruct "Hcase" as (p) "[Hslot Hopen]". iExists p. iFrame "Hslot".
      iIntros "Hk Hslot". iDestruct ("Hopen" with "Hk Hslot") as (helper rt)
        "(Href & Hinit & Htrace & Hcount & Htype & Hblank & Hfresh & Hclose)".
      iPoseProof (wp__Py_NewReference with "Href Hinit Hcount Htrace") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(Hlo & Hhi & Htrace)".
      iFrame. by iApply "Hclose".
    - iIntros "Hk". iDestruct ("Hcase" with "Hk") as (d flags extra failure Hflags)
        "(Hentries & Htype & Halloc & Hclose)".
      iPoseProof (wp__PyObject_GC_New _ _ _ _ 40 _ _ Hflags ltac:(done)
        with "Hentries Htype Halloc") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[Hdata Hresult]".
      iSpecialize ("Hclose" with "Hdata").
      iDestruct "Hresult" as "[[-> Hfail]|Hok]".
      + iExists NULL_loc. rewrite decide_True; last done.
        iSplit; first done. iSplitR; first iApply wp_if_precond_null.
        iDestruct "Hclose" as "[Hfail' _]". by iApply "Hfail'".
      + iDestruct "Hok" as (p ->) "(%Hnz & Htype & Hlo & Hhi & Hblank & Hfresh & Hextra)".
        iPoseProof (field_bounds with "Htype") as "#Hb".
        iExists p. rewrite decide_False; last by intros ->.
        iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
        iDestruct "Hclose" as "[_ Hready]". iFrame. by iApply "Hready".
  Qed.
End Supply.
