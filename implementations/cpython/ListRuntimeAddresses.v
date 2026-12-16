From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool ListRuntime ListRows.

Section Addresses.
  Context `{Countable Id}.
  Implicit Types (w : sequence_world Id) (x : Id) (ptr alt : Id -> loc).

  Definition addresses_agree w ptr alt :=
    ∀ x, live (sequence_heap w) x -> ptr x = alt x.

  Lemma addresses_symmetric w ptr alt :
    addresses_agree w ptr alt -> addresses_agree w alt ptr.
  Proof. intros Hagree x Hlive. by rewrite Hagree. Qed.

  Lemma same_item_addresses w ptr alt ys :
    addresses_agree w ptr alt -> items_live w ys -> ptr <$> ys = alt <$> ys.
  Proof.
    intros Hagree Hlive. induction ys as [|x ys IH]; first done.
    rewrite !fmap_cons (Hagree x (Hlive x ltac:(by left))).
    f_equal. apply IH. intros y Hy. apply Hlive. by right.
  Qed.

  Lemma same_sequence_addresses w ptr alt x h family ys :
    consistent w -> heap_closed (sequence_heap w) -> addresses_agree w ptr alt ->
    payloads w !! x = Some (h, Published family ys) ->
    ptr x = alt x ∧ ptr (sequence_class h) = alt (sequence_class h) ∧
    ptr <$> ys = alt <$> ys.
  Proof.
    intros Hconsistent Hclosed Hagree Hrow.
    have Hx := Hconsistent _ _ _ Hrow. split.
    - apply Hagree. by eexists.
    - split.
      + apply Hagree. apply (proj1 (Hclosed _ _ Hx)). left.
        by apply sequence_class_edge.
      + apply (same_item_addresses w _ _ _ Hagree).
        by eapply published_items_live.
  Qed.

  Context `{!refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (λ ptr, list_runtime token γ η ptr outside resident reserve).

  Lemma list_runtime_facts ptr w err :
    runtime ptr w err -∗ ⌜consistent w ∧ heap_closed (sequence_heap w)⌝.
  Proof.
    iIntros "(%roots & %pool & _ & (%Hconsistent & Hstore & _) & _)".
    iDestruct (store_closed with "Hstore") as %Hclosed. done.
  Qed.

  (* The address map is total for convenient use in predicates. A
     representation only constrains it on currently live identities. *)
  Lemma list_runtime_readdress ptr alt w err :
    addresses_agree w ptr alt -> runtime ptr w err -∗ runtime alt w err.
  Proof.
    iIntros (Hagree) "Hw".
    iDestruct (list_runtime_facts with "Hw") as %[Hconsistent Hclosed].
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iExists roots, pool. iFrame "Hseq Hreserve". iSplit; first done.
    iSplitL "Hcounts".
    { iApply (big_sepM_mono with "Hcounts"). intros x [entry|] Hx; last done.
      by rewrite /count_cell (Hagree x (ex_intro _ entry Hx)). }
    iSplitL "Hupper".
    { iApply (big_sepM_mono with "Hupper"). intros x [entry|] Hx; last done.
      by rewrite /upper_cell (Hagree x (ex_intro _ entry Hx)). }
    iApply (big_sepM_mono with "Hrows"). intros x [h [[|] slots|[|] ys]] Hrow; try done.
    destruct (same_sequence_addresses _ _ _ _ _ _ _ Hconsistent Hclosed Hagree Hrow)
      as (Hx & Hclass & Hitems).
    by rewrite /list_row /stored_list Hx Hclass Hitems.
  Qed.
End Addresses.
