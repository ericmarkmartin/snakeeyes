From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck ListResizeFrame ListSlots.

Local Open Scope Z_scope.

Section Rows.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Implicit Types (w : sequence_world Id) (x : Id)
    (header : sequence_header Id) (items : list Id).

  Definition stored_list x header items : iProp Σ :=
    (∃ base cap flags, ⌜feature flags (1 ≪ 25) = true⌝ ∗
      object_type (ptr x) (ptr (sequence_class header)) ∗
      type_flags (ptr (sequence_class header)) flags ∗
      list_header (ptr x) base (Z.of_nat (length items)) cap ∗
      list_slots token base (ptr <$> items) cap)%I.

  (* A completed list is made available to the public API through
     publication. Builders with holes cannot be looked up as complete. *)
  Definition list_row x (row : sequence_entry Id) : iProp Σ :=
    let '(header, phase) := row in
    match phase with
    | Published ListPayload items =>
        published γ η x 1 header ListPayload items ∗ stored_list x header items
    | PrivateSlots ListPayload slots => ⌜initialized slots = None⌝
    | _ => emp
    end%I.

  Definition list_rows w := ([∗ map] x ↦ row ∈ payloads w, list_row x row)%I.
  Definition other_lists w x := ([∗ map] z ↦ row ∈ delete x (payloads w), list_row z row)%I.

  Lemma open_list_row w x items :
    storage_contents ListPayload w x = Some items ->
    list_rows w -∗ ∃ header, ⌜payloads w !! x = Some (header, Published ListPayload items)⌝ ∗
      published γ η x 1 header ListPayload items ∗ stored_list x header items ∗ other_lists w x.
  Proof.
    rewrite /storage_contents /list_rows /other_lists.
    destruct (payloads w !! x) as [[header phase]|] eqn:Hx; last discriminate.
    rewrite (big_sepM_delete _ _ _ _ Hx).
    destruct phase as [[|] slots|[|] ys]; try discriminate.
    - intros Hfull. iIntros "[%Hhole _]". simpl in Hfull. congruence.
    - simpl. rewrite initialized_full. intros [= ->].
      iIntros "[[Hpub Hentry] Hrest]". iExists header. by iFrame.
  Qed.

  Lemma close_list_row w x header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    published γ η x 1 header ListPayload items -∗ stored_list x header items -∗
    other_lists w x -∗ list_rows w.
  Proof.
    intros Hx. rewrite /list_rows /other_lists (big_sepM_delete _ _ _ _ Hx).
    iIntros "Hp He Hr". by iFrame.
  Qed.

  Lemma update_list_row w x header items :
    published γ η x 1 header ListPayload items -∗ stored_list x header items -∗
    other_lists w x -∗ list_rows (put_payload w x header (Published ListPayload items)).
  Proof.
    rewrite /list_rows /other_lists /put_payload /= big_sepM_insert_delete.
    iIntros "Hp He Hr". by iFrame.
  Qed.

  (* The allocation bounds imply a stricter length bound than
     PY_SSIZE_T_MAX. This justifies the signed increment for every
     representable list, including a null empty array. *)
  Lemma list_slots_succ_bound base xs cap :
    list_slots token base xs cap -∗ ⌜0 < Z.of_nat (length xs) + 1 ≤ max_int i64⌝.
  Proof.
    iDestruct 1 as (old [Hfit Hcontents]) "Hdata".
    destruct old as [data|]; last by destruct Hcontents as [-> _].
    iDestruct "Hdata" as "[_ Hdata]".
    iPoseProof (heap_mapsto_loc_in_bounds with "Hdata") as "#Hbounds".
    iDestruct (loc_in_bounds_ptr_in_range with "Hbounds") as %[Hlow Hhigh].
    iPureIntro. destruct Hcontents as [Hsize _].
    change (1 ≤ base.2) in Hlow. change (base.2 + length data ≤ 2^64 - 2) in Hhigh.
    change (0 < Z.of_nat (length xs) + 1 ≤ 2^63 - 1). lia.
  Qed.
End Rows.
