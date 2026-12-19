From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph RegisteredContext.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary HandleTable HandleDrop ExceptionSlot.
From SnakeEyes.CPython Require Import ReferenceWrappers ReferenceCounts CountWord Immortal Decrement
  Release ReleaseCounts DropContinuation ExceptionSlotState.

Section Release.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable f : field.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Variable row : W -> iProp Σ.
  Local Notation ptr := (address tab).
  Local Notation get := (Iris.ExceptionSlot.value site m f).
  Local Notation graph w := (ContextEdge.heap site (get w)).
  Local Notation physical := (slot_physical site m f tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m f physical).
  Local Notation count := (external_count (λ _, outside)).
  Local Notation held := (accepted_ref (root γ)).

  (* A zero-count callback receives the committed field, the exact
     root ledger after the decrement and the count words of every
     other live object. It has access to the updated record. *)
  Definition slot_dying x w rs err :=
    (⌜live (graph w) x⌝ ∗ ⌜x ∉ with_indicator rs err⌝ ∗ ⌜count (graph w) x = 0%nat⌝ ∗
     storage γ η site get w rs err ∗ row w ∗
     other_counts ptr (λ _, outside) (graph w) (with_indicator rs err) x ∗
     full_count (ptr x) 0 1)%I.

  Definition slot_final (dealloc : loc) value w rs err (Q : iProp Σ) : iProp Σ :=
    match value with
    | Some x => slot_dying x w rs err -∗ WP call_ptr dealloc (ptr x) {{ _, Q }}
    | None => emp
    end%I.

  Lemma slot_release dealloc w rs err x (Q : iProp Σ) :
    root γ x -∗ current w (register rs (Some x)) err -∗
    (slot_final dealloc (Some x) w rs err Q ∧ (current w rs err -∗ Q)) -∗
    can_release dealloc (ptr x) Q.
  Proof.
    iIntros "Hx Hw Hnext".
    iDestruct "Hw" as "([ (Hstore & Hvar & Herr) Hfact] & Hslot & Hlow & Hhigh)".
    iApply (counted_release_cont with "Hx Hstore Hlow Hhigh").
    rewrite /register indicator_drop. iSplit.
    + iDestruct "Hnext" as "[Hlast _]".
      iIntros (d Hd Hnone Hz) "Hstore Hothers Hzero".
      iApply "Hlast". iFrame "Hstore Hvar Herr Hfact Hslot Hothers Hzero".
      iPureIntro. split; first by exists d. done.
    + iDestruct "Hnext" as "[_ Hkeep]". iIntros "Hstore Hlow Hhigh".
      iApply "Hkeep". by iFrame.
  Qed.

  Lemma wp_slot_drop xdec dealloc w rs err value raw (Q : iProp Σ) :
    val_to_loc raw = Some (location tab value) ->
    xdecref_entries xdec dealloc -∗ held value -∗ current w (register rs value) err -∗
    (slot_final dealloc value w rs err Q ∧ (current w rs err -∗ Q)) -∗
    WP Call (Val xdec) [Val raw] {{ _, Q }}.
  Proof.
    iIntros (Hv) "Hentries Hx Hw Hnext". destruct value as [x|].
    - have Hnz : ptr x ≠ NULL_loc by intros Heq; apply (nonnull tab x); rewrite Heq.
      change (val_to_loc raw = Some (ptr x)) in Hv.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Hbad]]; last contradiction.
      iApply (wp_xdec_nonnull with "Hentries").
      by iApply (slot_release with "Hx Hw Hnext").
    - iDestruct "Hentries" as (dec check) "[Hxdec _]".
      iApply (wp_nullable_reference _ _ _ _ _ Hv with "Hxdec []"); first iApply wp_if_precond_null.
      rewrite decide_True; last done. iDestruct "Hnext" as "[_ Hkeep]". by iApply "Hkeep".
  Qed.
End Release.
