From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Exception Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts CountedIdentity
  Headers Thread Indicator Raised.

Section ThreadState.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable instance : E -> Id.
  Variable tls t : loc.
  Variable rest : object_heap Id -> iProp Σ.

  Local Notation owned := (counted_owned γ ptr).

  Definition exception_owned p e := owned p (instance e).

  (* The pending reference is one of the logical roots already counted
     by [physical_counts]. Moving it into or out of the thread changes
     neither the root multiset nor a C reference count. *)
  Definition thread_rest h err : iProp Σ :=
    (thread_cell tls t ∗ pending_ref exception_owned t err ∗ class_cells ptr h ∗ rest h)%I.

  Definition thread_runtime := release_runtime γ ptr outside thread_rest.

  Lemma counted_thread_access :
    ⊢ thread_access thread_runtime tls t.
  Proof.
    iIntros "!>" (h err) "Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Htls & Hrest)".
    iFrame "Htls". iIntros "Htls". iExists roots. by iFrame.
  Qed.

  Lemma counted_pending_access :
    ⊢ pending_access thread_runtime exception_owned t.
  Proof.
    iIntros "!>" (h err) "Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Htls & Hpending & Hrest)".
    iFrame "Hpending". iIntros (fresh) "Hpending". iExists roots. by iFrame.
  Qed.

  (* A rooted instance always has a live entry. The default value
     makes this lookup total on unrelated heaps. *)
  Definition exception_address (h : object_heap Id) e :=
    match h !! instance e with
    | Some (Some d) => ptr (class_id d)
    | _ => NULL_loc
    end.

  Lemma counted_indicator_access :
    ⊢ indicator_access thread_runtime exception_address t.
  Proof.
    iIntros "!>" (h err) "Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hrest)".
    iDestruct "Hpending" as (v) "[Hcell Href]".
    destruct err as [e|].
    - iDestruct "Href" as (p [Hv Hnz]) "[-> Hroot]".
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; last by rewrite Hnull in Hnz.
      iDestruct (root_live with "Hstore Hroot") as %[d Hobj].
      iDestruct (store_closed with "Hstore") as %Hclosed.
      have Hlive := live_class _ _ (class_of_live _ _ _ Hclosed Hobj).
      iAssert (loc_in_bounds (ptr (class_id d)) 0) as "#Hbounds".
      { iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]". }
      iDestruct (big_sepM_lookup_acc (class_cell ptr) h (instance e) (Some d) Hobj
        with "Hheaders") as "[Htype Hclose]".
      iExists (ptr (instance e)). rewrite /object_at in Hobj.
      rewrite /indicator_view /exception_address Hobj.
      iSplitL "Hcell Htype"; first by iFrame "Hcell Htype Hbounds".
      iIntros "(Hcell & Htype & _)". iExists roots.
      iFrame "Hstore Hcounts Hupper Htls Hrest". iSplitR "Hclose Htype".
      + iExists (val_of_loc (ptr (instance e))). iFrame. iExists (ptr (instance e)). by iFrame.
      + by iApply "Hclose".
    - iDestruct "Href" as %Hv. iExists NULL_loc.
      iSplitL "Hcell"; first by iExists v; iFrame.
      iDestruct 1 as (u Hu) "Hcell". iExists roots. by iFrame.
  Qed.
End ThreadState.
