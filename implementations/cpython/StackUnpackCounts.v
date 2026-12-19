From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects DictWalk Memory
  VectorArguments VectorCall PackedArguments.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import DictWalk Unary.
From SnakeEyes.CPython Require Import Payload MemoryTable MemoryFrame MemoryGC MemoryApi
  ReferenceCounts ReferenceCode Retain ReleaseCode Release ReleaseCounts TupleNewFrame
  VectorDictFrame KeywordLoad StackFreeFrame StackFreeApi StackFreeCounts
  StackUnpackFrame StackUnpackSize StackUnpack StackUnpackDisposal StackUnpackResult
  StackUnpackFactory StackUnpackApi.

Local Open Scope Z_scope.

Section Counts.
  Context {Key S E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Local Notation heap := (object_heap Id).
  Variable m : vector_model heap Id Key S E.
  Variable walk : walk_model heap Id E.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable state : heap -> option E -> iProp Σ.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable dict : dict_symbols.
  Variable prepare : effect heap (expanded_args Id) E.
  Local Notation runtime := (release_runtime γ ptr outside state).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation release := (released outside finalize).

  Lemma su_counted_disposal e size rt N tbl dealloc check arg :
    sf_entries dict e size -∗
    fntbl_entry (sf_mem e) (memory_body rt MemDomain FreeOp) -∗
    fixed_allocator N rt MemDomain tbl -∗ free_callback token MemDomain tbl -∗
    fntbl_entry (sf_dec e) (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    sf_key_size ptr state arg.1 (Z.of_nat (length (vector_keywords arg.2))) -∗
    su_disposal runtime owned ptr token release dict arg.
  Proof.
    iIntros "Hentries Hmem Htable Hfree Hdec Hcheck Hfinal Hkey".
    iIntros (array bytes v Hv Hfit) "Hloan".
    by iApply (sf_counted_dispose γ ptr outside state finalize token dict e size rt N tbl
      dealloc check array 1 bytes arg v Hv Hfit
      with "Hentries Hmem Htable Hfree Hdec Hcheck Hfinal Hloan Hkey").
  Qed.

  (* Each successful _Py_NewRef acquires one graph root via the actual
     increment, even for repeated pointers or saturated counts. *)
  Theorem su_counted_load source a e inc rt N tbl t src k v xs kws w R :
    kws ≠ [] -> val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    su_entries dict e -∗ fntbl_entry (su_tuple e) (tuple_new_body a) -∗
    fntbl_entry (su_malloc e) (memory_body rt MemDomain MallocOp) -∗
    fntbl_entry (su_free e) (memory_body rt MemDomain FreeOp) -∗
    fixed_allocator N rt MemDomain tbl -∗
    malloc_callback (aligned_ticket token) MemDomain tbl -∗
    free_callback token MemDomain tbl -∗
    fntbl_entry (su_retain e) (impl__Py_NewRef inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗
    dict_next_spec walk runtime source live (λ _ : heap, ptr) (su_next e) -∗
    dict_size k (Z.of_nat (length kws)) -∗
    (dict_size k (Z.of_nat (length kws)) -∗
      WP call_ptr (su_oom e) t {{ _, R ∗ su_fail runtime prepare w }} ∧
      (⌜su_over (length xs) (length kws) = false⌝ -∗
        su_factory m walk runtime source owned live ptr token release dict prepare
          a e t src k xs kws w R)) -∗
    kw_load m runtime owned ptr release dict prepare t src k v xs kws w R.
  Proof.
    iIntros (Hkws Hv)
      "Hfn Htuple Hmalloc Hfree #Htable Halloc Hrelease Hnew Hinc Hnext Hdict Hprepare".
    iApply (implement_kw_load m walk runtime source owned live ptr token release dict prepare
      a e t src k v xs kws w R Hkws Hv with "[-Hdict Hprepare] Hdict Hprepare").
    iPoseProof (wp_malloc_api with "Hmalloc Htable Halloc") as "#Hallocate".
    iPoseProof (wp_free_api with "Hfree Htable Hrelease") as "#Hreclaim".
    iFrame "Hfn Htuple Hallocate Hreclaim Hnext".
    iApply (wp__Py_NewRef with "Hnew Hinc []"). by iApply counted_borrows.
  Qed.
End Counts.
