From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Protocol.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Protocol.
From SnakeEyes.CPython Require Import Fields SizeDispatch ProtocolCode Probe IteratorChecks
  Headers ReferenceCounts Thread ThreadCounts NextError Next NextHelpers.

Local Open Scope string_scope.

Section NextHeap.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable instance : E -> Id.
  Local Notation heap := (object_heap Id).
  Local Notation receiver := (counted_receiver γ ptr).

  Variable methods : heap -> Id -> option addr.
  Variable stub : addr.
  Variable capabilities : heap -> Id -> capability -> bool.
  Variable env : next_symbols.
  Variable lib : support_symbols.
  Variable rest : heap -> iProp Σ.

  (* Each class stores its own slot. Objects with the same class borrow
     that one field, including when an object is its own class. *)
  Definition next_cell h x (entry : option (object_record Id)) : iProp Σ :=
    match entry with
    | Some d =>
        match kind d with
        | ClassBases _ => ptr_field (ptr x) struct__typeobject "tp_iternext" (pointer (methods h x))
        | _ => emp
        end
    | None => emp
    end%I.

  Definition next_cells h : iProp Σ := ([∗ map] x ↦ entry ∈ h, next_cell h x entry)%I.

  Definition slots_rest h : iProp Σ :=
    (thread_cell (next_stop_cell env) (next_stop_type env) ∗ next_cells h ∗ rest h)%I.

  Definition next_runtime :=
    thread_runtime γ ptr outside instance (support_tls lib) (next_state env) slots_rest.

  Definition next_target (h : heap) x : option addr :=
    match h !! x with
    | Some (Some d) => methods h (class_id d)
    | _ => None
    end.

  Definition next_capabilities h x k :=
    match k with
    | NextSlot => live_method stub (next_target h x)
    | _ => capabilities h x k
    end.

  (* The default is unreachable when the iterator check succeeds. *)
  Definition next_address h x := default stub (next_target h x).

  Lemma counted_stop_access : ⊢ stop_access next_runtime env.
  Proof.
    iIntros "!>" (h e) "Hw".
    iDestruct "Hw" as (roots)
      "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hstop & Hrest)".
    iDestruct "Hstop" as "[%Hlayout Hstop]". iDestruct "Hstop" as (q) "Hstop".
    iSplit; first done. iExists q. iFrame "Hstop". iIntros "Hstop".
    iExists roots. iFrame "Hstore Hcounts Hupper Htls Hpending Hheaders Hrest".
    iSplit; first done. by iExists q.
  Qed.

  Lemma counted_next_access :
    ⊢ next_access next_runtime (exception_address ptr instance) (exception_owned γ ptr instance)
        env lib.
  Proof.
    iSplit; first iApply counted_thread_access.
    iSplit; first iApply counted_indicator_access.
    iSplit; first iApply counted_pending_access.
    iApply counted_stop_access.
  Qed.

  Lemma open_next_fields p x h err :
    receiver p x -∗ next_runtime h err -∗
    ∃ t, iterator_fields p t (next_target h x) ∗
      (iterator_fields p t (next_target h x) -∗ receiver p x ∗ next_runtime h err).
  Proof.
    iIntros "[-> Hfact] Hw". iDestruct "Hfact" as (q d) "Hfact".
    iDestruct "Hw" as (roots)
      "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hstop & Hslots & Hrest)".
    iDestruct (object_lookup with "Hstore Hfact") as %Hx.
    iDestruct (object_class with "Hstore Hfact") as %(cls & bases & Hcls & Hkind).
    iDestruct (big_sepM_lookup_acc (class_cell ptr) h x (Some d) Hx with "Hheaders")
      as "[Htype Hclose]".
    iDestruct (big_sepM_lookup_acc (next_cell h) h (class_id d) (Some cls) Hcls with "Hslots")
      as "[Hslot Hrestore]".
    iExists (ptr (class_id d)). rewrite /object_at in Hx.
    rewrite /next_target Hx /next_cell Hkind.
    iSplitL "Htype Hslot"; first by iFrame.
    iIntros "[Htype Hslot]". iSplitL "Hfact".
    - iSplit; first done. by iExists q, d.
    - iExists roots. iFrame "Hstore Hcounts Hupper Htls Hpending Hstop Hrest".
      iSplitL "Hclose Htype"; first by iApply "Hclose".
      by iApply "Hrestore".
  Qed.

  Lemma counted_next_fields :
    ⊢ next_fields next_runtime receiver next_capabilities next_address.
  Proof.
    iIntros "!>" (p x h Hiter) "Hp Hw".
    iDestruct (open_next_fields with "Hp Hw") as (t) "[[Hobj Hslot] Hclose]".
    rewrite /supports /next_capabilities in Hiter. rewrite /next_address.
    destruct (next_target h x) as [f|] eqn:Htarget; last discriminate.
    iExists t. iFrame "Hobj Hslot". iIntros "Hobj Hslot".
    iApply "Hclose". by iFrame.
  Qed.

  (* The predicate tested by PyIter_Check is precisely the one used to
     justify the subsequent call to the receiver's live tp_iternext. *)
  Lemma wp_counted_PyIter_Check api :
    fntbl_entry (next_type env) impl_Py_TYPE -∗
    fntbl_entry api (impl_PyIter_Check (next_type env) (fn_loc stub)) -∗
    check_spec next_capabilities next_runtime receiver CheckIterator api.
  Proof.
    iIntros "#Htype #Hfn !>" (p x h err) "Hp Hw".
    iDestruct (open_next_fields with "Hp Hw") as (t) "[Hfields Hclose]".
    iPoseProof (read_PyIter_Check_at _ _ _ p t (next_target h x) with "Htype Hfn") as "#Hcheck".
    iApply ("Hcheck" with "Hfields"). iIntros (v Hv) "Hfields".
    iSplit; last by iApply "Hclose". iPureIntro.
    rewrite /supports /next_capabilities. by destruct (live_method stub (next_target h x)).
  Qed.
End NextHeap.
