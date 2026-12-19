From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory VectorArguments PackedArguments.
From SnakeEyes.Iris Require Import Ownership LengthConversion.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import Payload MemoryTable MemoryFrame MemoryApi ReferenceCounts
  ReleaseCode Release ReleaseCounts VectorDictFrame BoundArguments KeywordRelease
  StackFreeFrame StackFreeMemory StackFreeBinding StackFreeApi.

Local Open Scope Z_scope.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable state : heap -> option E -> iProp Σ.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Local Notation runtime := (release_runtime γ ptr outside state).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation release := (released outside finalize).

  (* No nonfinal assumption. At count one the deallocator receives
     the zero count, the remaining roots and the original indicator. *)
  Lemma sf_counted_drop e dealloc check :
    fntbl_entry (sf_dec e) (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    drop_value_spec runtime (root γ) release (sf_drop ptr e).
  Proof.
    iIntros "#Hdec #Hcheck #Hfinal !>" (x err h) "Hx Hw".
    iApply (release_nonnull with "Hdec Hcheck").
    iApply (counted_release_one with "[] [$Hx] Hw"); last done.
    iIntros (roots d). by iApply "Hfinal".
  Qed.

  Definition sf_key_size key n : iProp Σ :=
    (∀ h err, ⌜live h key⌝ -∗ state h err -∗
      var_size (ptr key) n ∗ (var_size (ptr key) n -∗ state h err))%I.

  Lemma sf_names_counted key n :
    sf_key_size key n -∗ sf_names_return runtime owned (root γ) ptr key n.
  Proof.
    iIntros "Hread" (h err) "[_ [_ Hroot]] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hstate)".
    iDestruct (root_live with "Hstore Hroot") as %Hlive.
    iDestruct ("Hread" with "[] Hstate") as "[$ Hclose]"; first done.
    iIntros "Hsize". iFrame "Hroot". iExists roots. iFrame.
    by iApply "Hclose".
  Qed.

  Lemma sf_values_counted xs :
    bc_refs owned ptr xs -∗ sf_roots (root γ) xs.
  Proof.
    iIntros "Hxs". iApply (big_sepL_mono with "Hxs").
    iIntros (i y _) "[_ [_ $]]".
  Qed.

  (* The generated memory dispatcher uses the installation's own
     allocator table. Only the underlying host free, the deallocator
     on a last release and the tuple layout accessor remain abstract. *)
  Lemma sf_counted_dispose dict e size rt N tbl dealloc check array q bytes arg v :
    val_to_Z v i64 = Some (Z.of_nat (positional_count arg.2)) ->
    Z.of_nat (length (vector_values arg.2)) ≤ max_int i64 ->
    sf_entries dict e size -∗
    fntbl_entry (sf_mem e) (memory_body rt MemDomain FreeOp) -∗
    fixed_allocator N rt MemDomain tbl -∗ free_callback token MemDomain tbl -∗
    fntbl_entry (sf_dec e) (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    sf_loan token array q (ptr <$> vector_values arg.2) -∗
    sf_key_size arg.1 (Z.of_nat (length (vector_keywords arg.2))) -∗
    kw_dispose runtime owned ptr release dict array (ptr arg.1) q bytes arg v.
  Proof.
    iIntros (Hv Hfit) "Hentries Hmem Htable Hfree Hdec Hcheck Hfinal Hloan Hkey".
    iPoseProof (wp_free_api with "Hmem Htable Hfree") as "#Hservice".
    iPoseProof (sf_counted_drop with "Hdec Hcheck Hfinal") as "#Hdrop".
    iPoseProof (sf_names_counted with "Hkey") as "Hnames".
    iApply (implement_kw_dispose _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hfit
      with "Hentries Hservice Hdrop Hloan Hnames []").
    iIntros "Hrefs". by iApply sf_values_counted.
  Qed.
End Counts.
