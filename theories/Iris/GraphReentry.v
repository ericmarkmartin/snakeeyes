From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  SequenceProducts GraphCollection GraphCollectionAPI GraphIndex GraphList GraphListEdit
  GraphListRelease SnapshotRetirement ListExchange GraphListExchange ListFinalizer LastRoot.
From SnakeEyes.Iris Require Import Ownership Methods CountedGraph GraphCollectionDrop
  GraphList GraphListClient GraphListEdit ListFinalizer GraphPlainRetirement.

Section Lists.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation ops := (operations cfg).
  Local Notation hold := (root γ).
  Local Notation state_at := (managed cfg γ η δ ζ).
  Implicit Types (w after : state) (rs : gmultiset Id) (x y : Id)
    (i : Z) (xs : list Id) (h : sequence_header Id).
  Variable profile : edit_profile cfg.
  Variable watched target : Id.
  Hypothesis permits : forall x g g',
    allowed watched target x g g' -> on_item_release ops x g g'.
  Local Notation effect := (ListFinalizer.result watched target cfg profile).
  Local Notation observe := (ListFinalizer.observe watched target).
  Local Notation exchange_reply := (GraphListExchange.reply cfg profile).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation set_one := (ListFinalizer.execute cfg γ η δ ζ profile watched target permits).

  (* Keeping one ordinary external root suffices to defer the finalizer. *)
  Lemma protected w rs x :
    x ∈ rs -> effect w rs x = w.
  Proof.
    intros Hin. rewrite /ListFinalizer.result.
    rewrite (held watched target w rs x); first done. rewrite /outstanding. multiset_solver.
  Qed.

  (* The new reference acquired by the exchange client protects the
     displaced item even when no other edge to it remains. *)
  Lemma exchange_keeps w rs x h xs i y :
    row w x h xs ->
    let r := exchange_reply w x h xs i y in
    state_at w rs None -∗ hold y ==∗
    state_at r.2 (acquired rs r.1) (pending r.1) ∗ hold y ∗ success_refs hold r.1 ∗
      ⌜exchange table x xs i y w r.1 r.2⌝.
  Proof.
    iIntros (Hrow r) "Hw Hy".
    iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %(_ & Hok & Hclosed).
    have Hxs := public_contents ops _ _ _ _ _ Hrow.
    have Hlive := contents_live cfg _ _ _ _ Hok Hclosed Hxs.
    iDestruct (input_valid cfg γ η δ ζ _ _ (Replace i y) with "Hw Hy") as %Hy.
    have Hr := reply_correct cfg profile w x h xs i y Hrow Hlive Hy. iFrame "%".
    iMod (GraphListClient.read cfg γ η δ ζ profile w rs x xs i Hxs with "Hw") as "[Hw Href]".
    rewrite /r /GraphListExchange.reply. destruct (at_index xs i) as [old|] eqn:Hi.
    - iMod (duplicate cfg γ η δ ζ w (rs ⊎ {[+ old +]}) None y with "Hw Hy")
        as "(Hw & Hy & Hcopy)".
      iMod (set_one w (rs ⊎ {[+ old +]}) x h xs i y Hrow with "Hw Hcopy") as "[Hw _]".
      have Hkept : old ∈ rs ⊎ {[+ old +]} by multiset_solver.
      iEval (rewrite /outcome /detached /before_drop Hi /= (protected _ _ _ Hkept)) in "Hw".
      iModIntro. iSplitL "Hw"; first done. by iFrame.
    - iModIntro. iSplitL "Hw"; first done. by iFrame.
  Qed.

  (* When a client retains the input before an invalid assignment,
     losing the stolen copy cannot run its last-root finalizer. *)
  Lemma retained_miss w rs x h xs i y :
    row w x h xs -> at_index xs i = None ->
    state_at w rs None -∗ hold y ==∗
    state_at w rs (Some (index_id (missing profile))) ∗ hold y.
  Proof.
    iIntros (Hrow Hi) "Hw Hy".
    iAssert ⌜y ∈ rs⌝%I as %Hkept.
    { iDestruct "Hw" as "[Hw _]".
      by iApply (external cfg γ η δ ζ w rs None y with "Hw Hy"). }
    iMod (duplicate cfg γ η δ ζ w rs None y with "Hw Hy") as "(Hw & $ & Hcopy)".
    iMod (set_one w rs x h xs i y Hrow with "Hw Hcopy") as "[Hw _]".
    by iEval (rewrite /outcome /detached /before_drop Hi /= (protected _ _ _ Hkept)) in "Hw".
  Qed.

  Lemma release_and_retire w rs x d :
    private cfg x -> payloads (graph w) !! x = None -> target ≠ x ->
    unheld (heap w) (outstanding w rs) x ->
    state_at w (rs ⊎ {[+ x +]}) None -∗ hold x -∗ object_fact γ x 1 d ==∗
    state_at (reclaim (effect w rs x) x) rs None ∗ retired γ x.
  Proof.
    iIntros (Hpriv Habs Hne Hlast) "Hw Hx Hd".
    iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %(_ & Hok & _).
    iMod (ListFinalizer.release cfg γ η δ ζ profile watched target w rs x with "Hw Hx") as "Hw".
    iApply (retire_last cfg γ η δ ζ _ _ _ d Hpriv with "Hw Hd").
    - rewrite /ListFinalizer.result.
      destruct (observe w rs x) as [[[h y] xs]|]; last done.
      rewrite /callback. destruct (admit_size profile _ _ _); last done.
      by rewrite /edit /put_payload /= lookup_insert_ne.
    - by apply not_resurrected.
  Qed.
End Lists.
