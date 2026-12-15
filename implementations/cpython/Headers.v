From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Calls.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import SizeDispatch Increment ReferenceCounts Promote.

Local Open Scope Z_scope.

Section Headers.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Implicit Types (x : Id) (h : object_heap Id) (d : object_record Id).

  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation address := (λ _ : object_heap Id, ptr).

  (* The bounds carried by a concrete header make the object's numeric
     address nonzero. This also covers saturated, read-only low words. *)
  Lemma counted_nonnull h roots x :
    live h x -> physical_counts ptr outside h roots -∗ ⌜(ptr x).2 <> 0⌝.
  Proof.
    iIntros (Hx) "Hcounts".
    iDestruct (expose_count ptr outside h roots x Hx with "Hcounts")
      as (n _) "[[#Hbounds _] _]".
    iDestruct (loc_in_bounds_ptr_in_range with "Hbounds") as %[Hmin _].
    rewrite /min_alloc_start in Hmin. iPureIntro. lia.
  Qed.

  Lemma counted_receiver_borrow :
    ⊢ receiver_borrow (counted_runtime γ ptr outside rest) receiver live address.
  Proof.
    iIntros "!>" (p x h) "[-> Hfact] Hw".
    iDestruct "Hfact" as (q d) "Hfact".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
    iDestruct (object_lookup with "Hstore Hfact") as %Hx.
    have Hlive : live h x by exists d.
    iDestruct (counted_nonnull h roots x Hlive with "Hcounts") as %Hnz. done.
  Qed.

  Definition class_cell x (entry : option (object_record Id)) : iProp Σ :=
    if entry is Some d then object_type (ptr x) (ptr (class_id d)) else emp%I.

  Definition class_cells h : iProp Σ :=
    ([∗ map] x ↦ entry ∈ h, class_cell x entry)%I.

  Definition headers_runtime :=
    counted_runtime γ ptr outside (λ h err, (class_cells h ∗ rest h err)%I).

  Lemma open_header p x h err :
    receiver p x -∗ headers_runtime h err -∗
    ∃ d, ⌜object_at h x d /\ is_class h (class_id d) /\ (ptr (class_id d)).2 <> 0⌝ ∗
      object_type p (ptr (class_id d)) ∗
      (object_type p (ptr (class_id d)) -∗ receiver p x ∗ headers_runtime h err).
  Proof.
    iIntros "[-> Hfact] Hw". iDestruct "Hfact" as (q d) "Hfact".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hclasses & Hrest)".
    iDestruct (object_lookup with "Hstore Hfact") as %Hx.
    iDestruct (object_class with "Hstore Hfact") as %Hclass.
    iDestruct (counted_nonnull _ _ _ (live_class _ _ Hclass) with "Hcounts") as %Hnz.
    iDestruct (big_sepM_lookup_acc class_cell h x (Some d) Hx with "Hclasses")
      as "[Htype Hclose]".
    iExists d. iSplit; first done. iFrame "Htype". iIntros "Htype".
    iSplitL "Hfact".
    - iSplit; first done. by iExists q, d.
    - iExists roots. iFrame "Hstore Hcounts Hrest". by iApply "Hclose".
  Qed.

  Variable model : call_model (object_heap Id) Id E.

  Definition reflects_classes : Prop :=
    (∀ h x d, object_at h x d -> actual_type model h x = class_id d) /\
    (∀ h t, is_class h t -> is_type model h t).

  Lemma counted_class_borrow :
    reflects_classes -> ⊢ class_borrow headers_runtime receiver live address model.
  Proof.
    intros [Hactual Htype]. iIntros "!>" (p x h) "Hp Hw".
    iDestruct (open_header with "Hp Hw") as (d Hfacts) "[Hobj Hclose]".
    destruct Hfacts as (Hx & Hclass & Hnz).
    rewrite (Hactual _ _ _ Hx). iFrame. iPureIntro.
    split; first by apply Htype. split; last done. by apply live_class.
  Qed.
End Headers.
