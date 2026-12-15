From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed
  SequenceStorage SequenceProducts ArrayTransfer HintExample ArrayDrainExample
  ArraySchedule QueueSchedule GraphCollection.
From SnakeEyes.Iris Require Import Contract Ownership RootList SequenceStorage
  ArrayTransfer QueueSchedule Methods Realization GraphIndicator GraphRoots CountedGraph.

From SnakeEyes.Runtime Require Import EffectProgram GraphCollectionAPI Remainder SnapshotRetirement.
From SnakeEyes.Iris Require Import Allocation GraphCollection GraphCollectionDrop
  GraphRemainder SnapshotRetirement.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation ops := (operations cfg).
  Local Notation hold := (root γ).
  Local Notation store := (queue γ η).
  Local Notation slot := (error_slot γ δ).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (k : array_kind)
    (f : failure) (n : Length.length_value maximum).
  Local Notation counted := (count cfg γ η δ ζ).
  Local Notation roots w rs err := (total (with_indicator rs err) (retained w) (waiting w)).

  Lemma valid_count w rs err :
    counted w rs err -∗
    ⌜safe cfg w /\ heap_closed (heap w) /\ (forall x, x ∈ roots w rs err -> live (heap w) x)⌝.
  Proof.
    iIntros "(%Hsafe & _ & ((_ & (%Hclosed & %Hlive & _) & _) & _) & _)".
    iPureIntro. by split.
  Qed.

  Lemma published_source w rs err x q h k xs :
    counted w rs err -∗ published γ η x q h k xs -∗
    ⌜live (heap w) x /\ contents (storage cfg) k w x = Some xs⌝.
  Proof.
    iIntros "(_ & _ & [Hs _] & _) Hd".
    iDestruct (payload_lookup with "Hs Hd") as %Hrow.
    iDestruct "Hs" as "[%Hok _]". iPureIntro. split.
    - exists (sequence_record h (Published k xs)). by apply Hok.
    - exact (public_contents ops _ _ _ _ _ Hrow).
  Qed.

  Lemma reclaim_after w rs err x h k xs :
    private cfg x -> x ∉ roots w rs err -> no_incoming (heap w) x ->
    counted w rs err -∗ published γ η x 1 h k xs ==∗
    counted (reclaim w x) rs err ∗ retired γ x.
  Proof.
    iIntros (Hpriv Hfree Hiso) "Hw Hd".
    iDestruct (published_source with "Hw Hd") as %[Hx _].
    iDestruct "Hw" as "(%Hsafe & Hw & [Hs Hr] & He)".
    have Hafter := safe_reclaim cfg w x Hsafe Hpriv Hx.
    iAssert (run (retire_entry γ η) x
      (λ _, sequence_store γ η (retire (graph w) x) (roots w rs err) ∗ retired γ x)%I)
      with "[Hs Hd]" as "H".
    { iExists (graph w),(roots w rs err),h,(Published k xs). iFrame "Hs Hd".
      do 2 (iSplit; first done). iIntros "$ $". }
    iMod (realize_retire γ η _ _ with "H") as (_) "[Hs $]".
    iMod (ghost_var_update (reclaim w x) with "Hw") as "Hw".
    iModIntro. by iFrame.
  Qed.

  Lemma take_index w rs x q h k xs i y :
    at_index xs i = Some y ->
    counted w rs None -∗ published γ η x q h k xs ==∗
    counted w (rs ⊎ {[+ y +]}) None ∗ published γ η x q h k xs ∗ hold y ∗
    ⌜contents (storage cfg) k w x = Some xs /\
      array_read (storage cfg) xs w i (Returned y) w⌝.
  Proof.
    iIntros (Hi) "Hw Hd".
    iDestruct (published_source with "Hw Hd") as %[_ Hrow].
    iDestruct "Hw" as "(%Hsafe & Hw & [Hs Hr] & He)".
    iMod (keep_index γ η ops _ _ _ _ _ _ _ _ _ Hi with "Hs Hd") as "(Hs & $ & $ & _)".
    have Heq : roots w rs None ⊎ {[+ y +]} = roots w (rs ⊎ {[+ y +]}) None
      by rewrite /total /with_indicator; multiset_solver.
    iEval (rewrite Heq) in "Hs". iModIntro. iSplitL; first by iFrame.
    iPureIntro. split; first done. by apply ReadHit.
  Qed.

  Definition disposable w rs err x :=
    private cfg x /\ x ∉ roots w rs err /\ no_incoming (heap w) x.

  (* The held queue does not include the new identity. Even the old
     unread occurrences could not have pointed to the new container. *)
  Lemma fresh_disposable w rs x later k :
    spare w = x :: later ->
    counted w rs None -∗
    ⌜disposable (committed cfg w k x later) rs None x /\ x ∉ waiting w⌝.
  Proof.
    iIntros (Hspare) "Hw".
    iDestruct (valid_count with "Hw") as %(Hsafe & Hclosed & Hlive). iPureIntro.
    have Hfresh := GraphCollection.fresh cfg w x later Hsafe Hspare.
    have Hfree : x ∉ roots w rs None.
    { intros Hin. by apply (distinct_from_live w x x Hfresh (Hlive _ Hin)). }
    split.
    - split; first exact (reserved_private cfg w x Hsafe Hfresh). split.
      + change (x ∉ total (with_indicator rs None) (retained w) []).
        rewrite /total list_to_set_disj_nil. rewrite /total in Hfree. multiset_solver.
      + apply fresh_no_incoming; done.
    - rewrite -elem_of_list_to_set_disj. rewrite /total in Hfree. multiset_solver.
  Qed.

  Lemma disposable_extra w rs x err y :
    disposable w rs err x -> x ≠ y -> disposable w (rs ⊎ {[+ y +]}) err x.
  Proof.
    intros [Hpriv [Hfree Hiso]] Hne. split; first done. split; last done.
    destruct err; rewrite /total /with_indicator in Hfree |- *; multiset_solver.
  Qed.

  Lemma disposable_error w rs x e :
    disposable w rs None x -> x ≠ e -> disposable w rs (Some e) x.
  Proof.
    intros [Hpriv [Hfree Hiso]] Hne. split; first done. split; last done.
    rewrite /total /with_indicator in Hfree |- *. multiset_solver.
  Qed.

  (* A missing result root and the absence of incoming edges are
     separate conditions. Dropping a root alone is insufficient. *)
  Lemma release_private w rs err x h k xs :
    disposable w rs err x ->
    counted w (rs ⊎ {[+ x +]}) err -∗ hold x -∗ published γ η x 1 h k xs ==∗
    counted (reclaim w x) rs err ∗ retired γ x.
  Proof.
    iIntros ([Hpriv [Hfree Hiso]]) "Hw Hx Hd".
    iMod (release_spare cfg γ η δ ζ w rs err x with "Hw Hx") as "Hw".
    by iApply (reclaim_after w rs err x h k xs Hpriv Hfree Hiso with "Hw Hd").
  Qed.

  Lemma collect_fresh w rs x later k f n :
    spare w = x :: later -> forecast f n k (length (waiting w)) = None ->
    counted w rs None ==∗
    counted (reclaim (committed cfg w k x later) x) rs None ∗ retired γ x.
  Proof.
    iIntros (Hspare Hfinish) "Hw".
    iDestruct (fresh_disposable w rs x later k Hspare with "Hw") as %[Hfree _].
    iMod (perform cfg γ η δ ζ rs w f n k with "Hw") as "H".
    iEval (rewrite /convert Hspare Hfinish) in "H".
    iDestruct "H" as "(Hw & Hx & Hd & _)".
    by iApply (release_private _ rs None _ _ _ _ Hfree with "Hw Hx Hd").
  Qed.

  Lemma collect_promoted w rs x later k f n i y :
    spare w = x :: later -> forecast f n k (length (waiting w)) = None ->
    at_index (waiting w) i = Some y ->
    let after := reclaim (committed cfg w k x later) x in
    counted w rs None ==∗
    counted after (rs ⊎ {[+ y +]}) None ∗ retired γ x ∗ hold y ∗
    ⌜live (heap after) y /\ x ≠ y /\ contents (storage cfg) k after x = None⌝.
  Proof.
    iIntros (Hspare Hfinish Hi after) "Hw".
    iDestruct (fresh_disposable w rs x later k Hspare with "Hw") as %[Hfree Hnot].
    have Hne : x ≠ y by intros ->; apply Hnot; exact (index_member _ _ _ Hi).
    have Hsafe := disposable_extra _ _ _ _ _ Hfree Hne.
    iMod (perform cfg γ η δ ζ rs w f n k with "Hw") as "H".
    iEval (rewrite /convert Hspare Hfinish) in "H".
    iDestruct "H" as "(Hw & Hx & Hd & _)".
    iMod (take_index _ (rs ⊎ {[+ x +]}) _ _ _ _ _ _ _ Hi with "Hw Hd")
      as "(Hw & Hd & Hy & _)".
    have Hswap : (rs ⊎ {[+ x +]}) ⊎ {[+ y +]} = (rs ⊎ {[+ y +]}) ⊎ {[+ x +]}
      by multiset_solver.
    iEval (rewrite Hswap) in "Hw".
    iMod (release_private _ _ None _ _ _ _ Hsafe with "Hw Hx Hd") as "[Hw $]".
    iDestruct (valid_count with "Hw") as %(_ & _ & Hlive).
    iModIntro. iFrame. iPureIntro. split.
    - apply Hlive. rewrite /total /with_indicator. multiset_solver.
    - split; first done. exact (proj2 (absent_after _ x k)).
  Qed.

  Local Notation acquired := (with_return (@Some Id)).

  (* The next conversion sees an exhausted source. Its new result, if
     any, has no items and cannot retain the old temporary. Allocation
     and late resize errors install distinct indicator identities. *)
  Lemma disposable_after w rs x f n k :
    safe cfg w -> live (heap w) x -> waiting w = [] -> disposable w rs None x ->
    let reply := convert cfg f n k w in
    disposable reply.2 (acquired rs reply.1) (pending reply.1) x.
  Proof.
    intros Hsafe Hx Hempty Hdisp.
    have Hpriv := proj1 Hdisp.
    rewrite /convert. destruct (spare w) as [|y later] eqn:Hspare.
    - apply disposable_error; first done. exact (proj1 (proj2 Hpriv)).
    - destruct (forecast _ _ _ _) as [e|].
      + rewrite (cancelled_empty w f n k Hempty). apply disposable_error; first done.
        exact (proj1 (proj2 (proj2 Hpriv)) e).
      + have Hfresh := GraphCollection.fresh cfg w y later Hsafe Hspare.
        have Hne : x ≠ y by have := distinct_from_live w y x Hfresh Hx; congruence.
        have Hmore := disposable_extra _ _ _ _ _ Hdisp Hne.
        split; first done. split.
        * have Hfree := proj1 (proj2 Hmore). rewrite Hempty in Hfree. exact Hfree.
        * apply after_empty; try done. exact (proj2 (proj2 Hdisp)).
  Qed.

  (* This is a further graph update after the generated client's
     release. It preserves the exact result root or pending exception
     while consuming the private tuple's entire payload permission. *)
  Lemma collect_temporary w rs x later f n :
    spare w = x :: later ->
    forecast f n TuplePayload (length (waiting w)) = None ->
    let mid := committed cfg w TuplePayload x later in
    let reply := convert cfg f n ListPayload mid in
    counted w rs None ==∗
    counted (reclaim reply.2 x) (acquired rs reply.1) (pending reply.1) ∗
    retired γ x ∗ success_refs hold reply.1 ∗ receipt cfg γ η mid ListPayload reply.1.
  Proof.
    iIntros (Hspare Hfinish mid reply) "Hw".
    iDestruct (valid_count with "Hw") as %(Hsafe & _).
    iDestruct (fresh_disposable w rs x later TuplePayload Hspare with "Hw") as %[Hfree _].
    have Hafter := safe_commit cfg w TuplePayload x later Hsafe Hspare.
    have Hx : live (heap mid) x.
    { eexists. rewrite /heap /mid /committed /copied /object_at /= lookup_insert_eq. done. }
    have Hdisp := disposable_after mid rs x f n ListPayload Hafter Hx eq_refl Hfree.
    have Hfirst : convert cfg f n TuplePayload w = (Returned x,mid)
      by rewrite /convert Hspare Hfinish.
    iMod (exact_roots cfg γ η δ ζ f n rs w with "Hw") as "H".
    iEval (rewrite /records /once /bind Hfirst) in "H".
    iDestruct "H" as "(Hw & $ & [Hd _] & $)".
    destruct Hdisp as [Hpriv [Hroot Hiso]].
    by iApply (reclaim_after reply.2 _ _ x _ _ _ Hpriv Hroot Hiso with "Hw Hd").
  Qed.
End Graph.
