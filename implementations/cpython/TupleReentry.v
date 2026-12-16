From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Array Reference.
From SnakeEyes.CPython Require Import SequenceCheck ReferenceCounts ReservePool
  IndexReadApi IndexLoans TupleReadLoans TupleCommit DropContinuation.
Local Open Scope Z_scope.

Section Reentry.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable rows : sequence_world Id -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation arrays := (storage_arrays effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation header := (fresh_header effects TuplePayload).
  Local Notation phase ys := (PrivateSlots TuplePayload (Some <$> ys)).
  Local Notation ready := (tuple_ready_row γ η ptr effects).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).
  Local Notation owned := (counted_owned γ ptr).
  Implicit Types (ys : list Id) (x y victim : Id) (w : sequence_world Id).

  Variable victim : Id.
  Local Notation runtime := (dying γ η ptr outside resident reserve rows victim).

  (* A remaining occurrence as a tuple item precludes this deallocation.
     In particular, replacing an item with another reference to itself
     cannot invoke its finalizer. *)
  Lemma ready_while_dying w err x ys :
    ready x ys -∗ runtime w err -∗
    ⌜contents arrays TuplePayload w x = Some ys ∧ items_live w ys ∧ victim ∉ ys⌝.
  Proof.
    iIntros "[Hready _] Hw".
    iAssert (⌜payloads w !! x = Some (header, phase ys) ∧ items_live w ys ∧
       object_at (sequence_heap w) x (sequence_record header (phase ys))⌝)%I as
       %(Hrow & Hlive & Hobj).
    { iDestruct "Hw" as (roots pool d) "(_ & _ & _ & _ & Hseq & _)".
      iDestruct (payload_lookup with "Hseq Hready") as %Hrow.
      iDestruct (payload_live with "Hseq Hready") as %Hlive.
      iDestruct "Hseq" as "(%Hconsistent & _)".
      iPureIntro. split; first done. split; first by apply full_slots_live.
      by apply Hconsistent. }
    iDestruct (dying_unreferenced _ _ _ _ _ _ _ _ _ _ _ _ Hobj with "Hw") as %Hnone.
    iPureIntro. split; first by eapply ready_contents.
    split; first done. intros Hin. apply Hnone.
    right. right. right. by rewrite initialized_record published_tuple.
  Qed.

  Definition ready_reader ys flags p x :=
    (⌜p = ptr x⌝ ∗ ready x ys ∗ type_flags (ptr cls) flags)%I.

  Lemma reentry_loans ys flags :
    feature flags (1 ≪ 26) = true ->
    ⊢ array_loans arrays runtime (ready_reader ys flags) alive address TuplePayload.
  Proof.
    intros Hflag. iApply (tuple_fields_loans ptr effects 1 header ys flags).
    iIntros "!>" (p x w) "(-> & Hready & Hflags) Hw".
    iDestruct (ready_while_dying with "Hready Hw") as %(Hitems & Hlive & _).
    iSplit; first done. iSplit; first done.
    iAssert (∀ y, ⌜y ∈ ys⌝ -∗ loc_in_bounds (ptr y) 0)%I as "#Hbounds".
    { iIntros (y Hy). by iApply (dying_bounds _ _ _ _ _ _ _ _ _ _ _ (Hlive y Hy) with "Hw"). }
    iFrame "Hbounds". iDestruct "Hready" as "[Hrow (Hb & Htype & Hlen & Harray)]".
    iSplitL "Hflags Hb Htype Hlen Harray".
    - rewrite /tuple_fields /fresh_header /=. by iFrame.
    - iIntros "(_ & Hb & Htype & Hflags & Hlen & Harray)".
      iFrame "Hw". rewrite /ready_reader /tuple_ready_row /stored_tuple /fresh_header /=.
      by iFrame.
  Qed.

  (* Read an initialized but still unpublished tuple during the
     zero-count continuation. The read uses the actual tuple getter,
     needs no diagnostic service and returns the entire borrowed row. *)
  Theorem wp_reentrant_get env api iv i x ys y flags w :
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some y ->
    feature flags (1 ≪ 26) = true ->
    read_entries TupleBorrow env api -∗ type_flags (ptr cls) flags -∗
    ready x ys -∗ runtime w None -∗
    WP call_index api (ptr x) iv {{ v,
      ⌜val_to_loc v = Some (ptr y) ∧ y ≠ victim⌝ ∗ type_flags (ptr cls) flags ∗
      ready x ys ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hhit Hflag) "Hfn Hflags Hready Hw".
    iDestruct (ready_while_dying with "Hready Hw") as %(Hitems & _ & Hnone).
    iPoseProof (wp_read_at_loan_guarded arrays runtime (ready_reader ys flags) owned alive address
      TupleBorrow env api (ptr x) iv ys x w i Hi Hitems with
      "Hfn [] [] [] [] [$Hready $Hflags] Hw") as "H"; try done.
    - iIntros (Hmiss). congruence.
    - by iApply reentry_loans.
    - iApply (wp_wand with "H"). iIntros (v) "[(_ & Hready & Hflags) Hresult]".
      iDestruct "Hresult" as (out after Hread) "Hresult".
      inversion Hread as [z Hz|]; subst; last congruence.
      have -> : z = y by congruence.
      iDestruct "Hresult" as "(%Hv & _ & Hw)". iFrame.
      iPureIntro. split; first by apply Hv.
      intros <-. apply Hnone. by eapply index_member.
  Qed.
End Reentry.
