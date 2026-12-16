From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC MemoryTable MemoryFrame MemoryApi UnicodeAllocation
  UnicodeNewCode UnicodeNewFrame UnicodeClass UnicodeNewRequest UnicodeNewObject UnicodeNew
  UnicodeRecord UnicodeMemory GCHeader GCReference Increment CountWord.

Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition new_alloc_case e c n Φ :=
    (new_nomemory e Φ ∧
      (∀ p, ⌜p ≠ NULL_loc⌝ -∗ raw_unicode token p c n -∗ new_object e p c n Φ))%I.

  Lemma new_alloc_from_api e c n Φ :
    malloc_api (aligned_ticket token) ObjectDomain (nu_malloc e) -∗
    new_alloc_case e c n Φ -∗ new_malloc e n Φ c.
  Proof.
    iIntros "#Hapi Hcases" (size Hsize).
    iPoseProof ("Hapi" $! size (allocation_size c n) with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "(%p & %Hr & [->|Halloc])".
    - iLeft. iSplit; first done. by iDestruct "Hcases" as "[$ _]".
    - iDestruct "Halloc" as (data [Hnz [_ [Hlen _]]]) "Hmem".
      destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iAssert (loc_in_bounds p 0) as "#Htest".
      { iDestruct "Hmem" as "[_ Hbytes]".
        by iApply (heap_mapsto_loc_in_bounds_0 with "Hbytes"). }
      iRight. iExists p. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      iDestruct "Hcases" as "[_ Huse]". iApply ("Huse" with "[] [Hmem]"); first done.
      iExists data. by iFrame.
  Qed.

  Definition unicode_malloc N rt tbl e :=
    (fntbl_entry (nu_malloc e) (memory_body rt ObjectDomain MallocOp) ∗
      fixed_allocator N rt ObjectDomain tbl ∗
      malloc_callback (aligned_ticket token) ObjectDomain tbl)%I.

  Lemma dispatch_unicode_malloc N rt tbl e :
    unicode_malloc N rt tbl e -∗ malloc_api (aligned_ticket token) ObjectDomain (nu_malloc e).
  Proof. iIntros "(Hapi & Htable & Hcb)". by iApply (wp_malloc_api with "Hapi Htable Hcb"). Qed.

  Definition new_entries e h api :=
    (fntbl_entry api (new_body e) ∗ initialize_entries h (nu_init e) ∗
      fntbl_entry (nu_store e) impl_snakeeyes_unicode_store)%I.

  (* The error reporter and _PyObject_Init may use the same tracer.
     Make their alternatives additive. Successful initialization
     returns the borrowed tracer, allowing the untouched reserve to
     be recovered without a duplicate assumption. *)
  Definition new_paths e h (R S : iProp Σ) :=
    ((WP Call (Val (nu_nomemory e)) [] {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗ R }}) ∧
     (tracer_disabled (runtime_global h) ∗ (tracer_disabled (runtime_global h) -∗ S)))%I.

  Definition new_owner e p c n :=
    (type_word p (nu_type e) ∗ low_count p 1 ∗ upper_half p ∗
      initialized_record p c n ∗ new_shell token p c n)%I.

  Definition new_result e refs c n (R S : iProp Σ) :=
    (unicode_space (R ∗ low_count (nu_type e) refs)
      (λ p, new_owner e p c n ∗ low_count (nu_type e) (incremented refs) ∗ S))%I.

  (* At an admitted positive size even a successful allocation may be
     uninitialized. Open the actual block before calling _PyObject_Init
     and keep every byte and the object-domain free ticket. *)
  Theorem wp_new_allocated e h api v u n m refs (R S : iProp Σ) :
    val_to_Z v i64 = Some n -> val_to_Z u u32 = Some m ->
    0 < n -> m ≤ 1114111 ->
    new_entries e h api -∗
    malloc_api (aligned_ticket token) ObjectDomain (nu_malloc e) -∗
    low_count (nu_type e) refs -∗ new_paths e h R S -∗
    WP Call (Val api) [Val v; Val u] {{ new_result e refs (storage_for m) n R S }}.
  Proof.
    iIntros (Hv Hu Hn Hm) "(Hfn & Hinit & Hstore) Hmalloc Href Hpaths".
    iApply (wp_PyUnicode_New _ _ _ _ _ _ _ Hv Hu with "Hfn").
    rewrite /new_route /new_request decide_False; last lia.
    rewrite decide_False; last lia. rewrite /new_attempt decide_False; last lia.
    destruct (decide (n > allocation_limit (storage_for m)));
      [|iApply (new_alloc_from_api with "Hmalloc"); iSplit].
    1,2: iDestruct "Hpaths" as "[Hoom _]"; iApply (wp_wand with "Hoom");
      iIntros (r) "[%Hr HR]"; iLeft; by iFrame.
    iIntros (p Hnz) "Hmem".
    iDestruct (split_raw_unicode _ _ _ n ltac:(lia) with "Hmem") as
      "(Hcount & Htype & Hrecord & Hshell)".
    iDestruct "Hpaths" as "[_ [Htrace Hclose]]".
    iPoseProof (wp__PyObject_Init_full with "Hinit Htype Hcount Href Htrace") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(Htype & Hcount & Hhi & Href & Htrace)".
    iSpecialize ("Hclose" with "Htrace").
    iFrame "Hstore Hrecord". iIntros "Hrecord". iRight. iExists p. iSplit; first done.
    iAssert (loc_in_bounds p 0) as "#Hp".
    { iDestruct "Htype" as "[#Hbase _]". iApply (loc_in_bounds_shorten with "Hbase"). lia. }
    iSplitR; first by iApply wp_if_precond_alloc. by iFrame.
  Qed.
End Allocate.
