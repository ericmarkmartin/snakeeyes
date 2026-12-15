From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Mutation
  SequenceStorage SequenceProducts HintExample ArrayDrainExample ArraySchedule GraphCollection
  GraphCollectionAPI SnapshotRetirement GraphList.
From SnakeEyes.Iris Require Import Contract Effects Ownership SequenceStorage QueueSchedule
  Reference Methods GraphHandles GraphIndicator GraphRoots CountedGraph GraphCollection
  GraphCollectionDrop GraphReclaim.

Section Lists.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation ops := (operations cfg).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation counted := (count cfg γ η δ ζ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation roots w rs := (total rs (retained w) (waiting w)).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (k : array_kind)
    (i : Z) (xs ys : list Id) (h : sequence_header Id).

  (* Sequence permissions live in the store, separate from input
     handles. The receiver and incoming value can be the same object. *)
  Definition rows (g : sequence_world Id) :=
    (⌜public g⌝ ∗ [∗ map] x ↦ entry ∈ payloads g,
      payload_fact γ η x 1 entry.1 entry.2)%I.
  Definition managed w rs err := (counted w rs err ∗ rows (graph w))%I.
  Definition runtime w err := (∃ rs, managed w rs err)%I.

  Lemma empty w rs err :
    payloads (graph w) = ∅ -> counted w rs err -∗ managed w rs err.
  Proof.
    iIntros (Hempty) "$". rewrite /rows Hempty big_sepM_empty.
    iSplit; last done. iPureIntro. by apply public_empty.
  Qed.

  Lemma list_row w rs err x xs :
    contents table ListPayload w x = Some xs ->
    managed w rs err -∗ ⌜∃ h, row w x h xs⌝.
  Proof.
    iIntros (Hrow) "[_ [%Hp _]]". iPureIntro.
    exact (known cfg w ListPayload x xs Hp Hrow).
  Qed.

  Lemma sound w rs err :
    managed w rs err -∗
    ⌜safe cfg w /\ consistent (graph w) /\ heap_closed (heap w)⌝.
  Proof.
    iIntros "[(%Hsafe & _ & ((%Hok & [%Hclosed _] & _) & _) & _) _]".
    iPureIntro. by split.
  Qed.

  Lemma consume w rs err x :
    managed w (rs ⊎ {[+ x +]}) err -∗ hold x ==∗ managed w rs err.
  Proof.
    iIntros "[Hw $] Hx". by iApply (release_spare cfg γ η δ ζ with "Hw Hx").
  Qed.

  Lemma fail w rs e :
    live (heap w) e -> managed w rs None ==∗ managed w rs (Some e).
  Proof.
    iIntros (He) "[Hw $]". by iApply (GraphCollection.raise cfg γ η δ ζ with "Hw").
  Qed.

  Lemma clear w rs e :
    managed w rs (Some e) ==∗ managed w rs None.
  Proof.
    iIntros "[Hw $]". by iApply (GraphCollection.clear cfg γ η δ ζ with "Hw").
  Qed.

  (* The stored permissions are replaced together with the unique
     world token. The update may exchange roots but fixes the queue
     and preserves every other row. *)
  Lemma open_list w rs x h xs :
    row w x h xs ->
    managed w rs None -∗
    sequence_store γ η (graph w) (roots w rs) ∗ published γ η x 1 h ListPayload xs ∗
    (∀ ys rs', sequence_store γ η (graph (edit w x h ys)) (roots w rs') -∗
       published γ η x 1 h ListPayload ys ==∗ managed (edit w x h ys) rs' None).
  Proof.
    iIntros (Hrow) "Hw".
    iDestruct (sound with "Hw") as %(Hsafe & Hok & _).
    iDestruct "Hw" as "[(_ & Hw & [Hs Hr] & He) [%Hp Hrows]]".
    iDestruct (big_sepM_insert_acc _ _ _ _ Hrow with "Hrows") as "[Hd Hput]".
    iFrame "Hs Hd". iIntros (ys rs') "Hs Hd".
    iPoseProof ("Hput" $! (h,Published ListPayload ys) with "Hd") as "Hrows".
    iMod (ghost_var_update (edit w x h ys) with "Hw") as "Hw".
    have Hsafe' := safe_edit cfg w x h xs ys Hsafe Hok Hrow.
    have Hp' : public (graph (edit w x h ys)) by apply public_put.
    iModIntro. by iFrame.
  Qed.

  Lemma insert_row w k x later :
    safe cfg w -> consistent (graph w) -> spare w = x :: later ->
    rows (graph w) -∗ published γ η x 1 (fresh_header ops k) k (waiting w) -∗
    rows (graph (GraphCollection.committed cfg w k x later)).
  Proof.
    iIntros (Hsafe Hok Hspare) "[%Hp Hrows] Hd".
    have Hfresh := fresh_row w x Hok (GraphCollection.fresh cfg w x later Hsafe Hspare).
    iSplit; first by iPureIntro; apply public_put.
    rewrite /= big_sepM_insert //=. by iFrame.
  Qed.

  Lemma store_receipt w f n k :
    safe cfg w -> consistent (graph w) ->
    let reply := convert cfg f n k w in
    rows (graph w) -∗ receipt cfg γ η w k reply.1 -∗ rows (graph reply.2).
  Proof.
    intros Hsafe Hok. rewrite /convert. destruct (spare w) as [|x later] eqn:Hspare.
    - by iIntros "$ _".
    - destruct (forecast _ _ _ _); first by iIntros "$ _".
      iIntros "Hrows [Hd _]". by iApply (insert_row w k x later Hsafe Hok Hspare with "Hrows Hd").
  Qed.

  Lemma collect w rs f n k :
    let reply := convert cfg f n k w in
    managed w rs None ==∗
    managed reply.2 (acquired rs reply.1) (pending reply.1) ∗ success_refs hold reply.1.
  Proof.
    iIntros (reply) "Hw". iDestruct (sound with "Hw") as %(Hsafe & Hok & _).
    iDestruct "Hw" as "[Hw Hrows]".
    iMod (perform cfg γ η δ ζ rs w f n k with "Hw") as "(Hw & $ & Hd)".
    iModIntro. iFrame "Hw". by iApply (store_receipt w f n k Hsafe Hok with "Hrows Hd").
  Qed.

  Lemma remove_row w rs err x h k xs :
    payloads (graph w) !! x = Some (h, Published k xs) -> disposable cfg w rs err x ->
    managed w rs err ==∗ managed (reclaim w x) rs err ∗ retired γ x.
  Proof.
    iIntros (Hrow [Hpriv [Hfree Hiso]]) "[Hw [%Hp Hrows]]".
    iEval (rewrite (big_sepM_delete _ _ _ _ Hrow)) in "Hrows".
    iDestruct "Hrows" as "[Hd Hrows]".
    iMod (reclaim_after cfg γ η δ ζ w rs err x h k xs Hpriv Hfree Hiso with "Hw Hd")
      as "[Hw $]".
    iModIntro. iFrame "Hw". iSplit; last done. iPureIntro. by apply public_remove.
  Qed.
End Lists.
