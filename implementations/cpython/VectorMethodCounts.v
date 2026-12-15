From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Calls Methods VectorCall.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import SizeDispatch Headers ReferenceCounts ReleaseCounts
  ReleaseCode MethodCounts ThreadCounts ExceptionCode CheckCallFrame VectorCountCode
  VectorFields VectorBridge VectorClients VectorCounts VectorMethodLookup VectorMethodClients.

Section Counted.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {K S E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable instance : E -> Id.
  Variable tls t : loc.
  Variable rest : heap -> iProp Σ.
  Variable m : vector_model heap Id K S E.
  Variable resolve : heap -> Id -> option addr.
  Variable env : vector_symbols.
  Variable checker : check_symbols.

  Local Notation state := (thread_rest γ ptr instance tls t rest).
  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation class := (exception_address ptr instance).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation target := (counted_method_target γ ptr).

  (* Lend the actual class cell from thread_rest. The remaining heap
     must supply flags, and the offset and function word when enabled. *)
  Definition vector_table_access : iProp Σ :=
    (□ ∀ h f d, ⌜object_at h f d⌝ -∗ object_type (ptr f) (ptr (class_id d)) -∗ rest h -∗
      ⌜is_Some (resolve h f) ↔ dispatch (calls m) h f = VectorCall⌝ ∗
      ∃ info, vector_fields (ptr f) (resolve h f) info ∗
      (vector_fields (ptr f) (resolve h f) info -∗
       object_type (ptr f) (ptr (class_id d)) ∗ rest h))%I.

  Lemma thread_vector_fields :
    vector_table_access -∗ counted_vector_fields ptr state m resolve.
  Proof.
    iIntros "#Hfields !>" (h f [d Hd]) "(Htls & Hpending & Hclasses & Hrest)".
    iDestruct (big_sepM_lookup_acc (class_cell ptr) h f (Some d) Hd
      with "Hclasses") as "[Hobj Hclose]".
    iDestruct ("Hfields" $! h f d with "[] Hobj Hrest") as "[$ Hfields']"; first done.
    iDestruct "Hfields'" as (info) "[Hfields' Hrestore]".
    iExists info. iFrame "Hfields'". iIntros "Hfields'".
    iDestruct ("Hrestore" with "Hfields'") as "[Hobj Hrest]".
    iFrame. by iApply "Hclose".
  Qed.

  Definition vector_code : iProp Σ :=
    (fntbl_entry (vc_get env) (impl__PyThreadState_GET tls) ∗
      fntbl_entry (vc_dispatch env) (vector_dispatch_body env) ∗
      vector_inline_entries env ∗ fntbl_entry (vc_count env) impl__PyVectorcall_NARGS ∗
      fntbl_entry (vc_check env) (check_body checker) ∗
      fntbl_entry (ck_occurred checker) (impl__PyErr_Occurred (vc_type env)))%I.

  Lemma counted_vector_implementation :
    vector_code -∗ vector_table_access -∗
    vector_callbacks m runtime owned owned ptr resolve -∗
    vector_fallback m runtime owned owned ptr env t resolve -∗
    vector_implementation m runtime owned owned ptr env t tls resolve checker class.
  Proof.
    iIntros "(Hget & Hdispatch & Hinline & Hcount & Hcheck & Hoccurred)
      Hfields Hcallbacks Hfallback".
    iDestruct "Hinline" as "(Hinline & Hfeature & #Htype & Hcopy)".
    iFrame "Hget Hdispatch Hinline Hfeature Htype Hcopy Hcount Hcheck Hoccurred Hcallbacks Hfallback".
    iSplit; first iApply counted_thread_access.
    iSplit; first iApply counted_indicator_access.
    iSplit; first iApply counted_check_live.
    iApply counted_vector_access. by iApply thread_vector_fields.
  Qed.

  Variable finalize : Id -> option E -> heap -> heap -> Prop.

  Theorem counted_vector_method dec get dealloc check :
    (forall h x, live h x -> live (heap_of m h) x) ->
    (forall callable err h after, released outside finalize (method_function callable) err h after ->
      drop_target (VectorCall.methods m) callable err h after) ->
    vector_code -∗ vector_table_access -∗
    vector_callbacks m runtime owned owned ptr resolve -∗
    vector_fallback m runtime owned owned ptr env t resolve -∗
    vm_get_method m runtime owned target ptr get -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    vector_method_implementation m runtime owned owned ptr env dec get t tls resolve checker class.
  Proof.
    iIntros (Hgraph Hrelease) "Hcode Hfields Hcall Hfallback Hfind Hdec Hcheck Hfree".
    iPoseProof (counted_vector_implementation with "Hcode Hfields Hcall Hfallback") as "Hlib".
    iFrame "Hlib". iSplit; first by iApply counted_vector_locations.
    iSplitL "Hfind"; first done.
    by iApply (counted_drop_method γ ptr outside state (VectorCall.methods m) finalize dec dealloc check
      Hrelease with "Hdec Hcheck Hfree").
  Qed.
End Counted.
