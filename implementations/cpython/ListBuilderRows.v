From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import SizeDispatch ListRows ListRuntime ReservePool.

Local Open Scope Z_scope.

Section Rows.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Implicit Types (w : sequence_world Id) (x : Id) (header : sequence_header Id)
    (slots : list (option Id)).

  (* Public rows still own the array. A private row leaves all its
     storage, including a completed array, with the construction right. *)
  Definition builder_row x (row : sequence_entry Id) : iProp Σ :=
    match row with
    | (_, PrivateSlots ListPayload _) => emp%I
    | _ => list_row token γ η ptr x row
    end.

  Definition builder_rows w := ([∗ map] x ↦ row ∈ payloads w, builder_row x row)%I.

  Definition builder_shell x slots :=
    (∃ header, builder γ η x header ListPayload slots ∗
      object_type (ptr x) (ptr (sequence_class header)))%I.

  Lemma start_builder_rows w :
    list_rows token γ η ptr w -∗ builder_rows w.
  Proof.
    iIntros "Hrows". iApply (big_sepM_mono with "Hrows").
    intros x [header [[|] slots|[|] items]] Hx; simpl; try done. by iIntros "_".
  Qed.

  Lemma start_builder_row w x header slots :
    payloads w !! x = None ->
    builder_rows w -∗ builder_rows (put_payload w x header (PrivateSlots ListPayload slots)).
  Proof.
    intros Hfresh. rewrite /builder_rows /put_payload /= big_sepM_insert //. by iIntros "$".
  Qed.

  Lemma update_builder_row w x header slots more :
    payloads w !! x = Some (header, PrivateSlots ListPayload slots) ->
    builder_rows w -∗ builder_rows (put_payload w x header (PrivateSlots ListPayload more)).
  Proof.
    intros Hx. rewrite /builder_rows /put_payload /= big_sepM_insert_delete
      (big_sepM_delete _ _ _ _ Hx). simpl. by iIntros "[$ $]".
  Qed.

  (* Closing the only completed builder re-establishes the ordinary
     list runtime, including resources for every other public list. *)
  Lemma close_builder_rows w x header slots :
    payloads w !! x = Some (header, PrivateSlots ListPayload slots) ->
    (∀ z h ss, z ≠ x -> payloads w !! z = Some (h, PrivateSlots ListPayload ss) ->
      initialized ss = None) ->
    builder_rows w -∗ other_lists token γ η ptr w x.
  Proof.
    intros Hx Hothers. rewrite /builder_rows (big_sepM_delete _ _ _ _ Hx).
    iIntros "[_ Hrest]". iApply (big_sepM_mono with "Hrest").
    intros z [h [[|] ss|[|] items]] Hz; simpl; try done.
    apply lookup_delete_Some in Hz as [Hne Hz]. iIntros "_". iPureIntro.
    by eapply (Hothers z h ss); [congruence|exact Hz].
  Qed.
End Rows.

Section TypeField.
  Context `{!refinedcG Σ}.

  Lemma builder_type_split p t :
    object_type p t -∗ object_type p t ∗ object_type p t.
  Proof.
    iIntros "(#Hp & %Hl & Ht)". iDestruct "Ht" as (q) "[H1 H2]".
    iSplitL "H1"; iFrame "Hp"; iSplit; try done; iExists (q / 2)%Qp; done.
  Qed.

  Lemma builder_type_agree p t u :
    object_type p t -∗ object_type p u -∗ ⌜t = u⌝.
  Proof.
    iIntros "(_ & _ & Ht) (_ & _ & Hu)".
    iDestruct "Ht" as (q) "Ht". iDestruct "Hu" as (r) "Hu".
    iDestruct (heap_mapsto_agree with "Ht Hu") as %Heq;
      first by rewrite !val_of_loc_n_length.
    iPureIntro. apply (f_equal val_to_loc) in Heq. by rewrite !val_to_of_loc in Heq; simplify_eq.
  Qed.
End TypeField.
