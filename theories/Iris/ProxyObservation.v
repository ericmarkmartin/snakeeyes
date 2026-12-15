From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Collection Tracing
  SequenceStorage DictWalk DictStorage GraphExtension GraphProxy.
From SnakeEyes.Iris Require Import Contract Realization Ownership GraphHandles GraphIndicator
  GraphRoots GraphReplies CountedGraph DictWalk DictStorage DictionaryState DictionaryCount
  GraphExtension.
From SnakeEyes.Iris Require Import Reference ObjectCall ProxyStorage GraphProxy.

Section Projection.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : proxy_config Id.
  Local Notation state := (dictionary_world Id).
  Local Notation slot := (candidate p).
  Local Notation hold := (root γ).
  Local Notation receive := (graph_handle γ).
  Local Notation keep := (resources γ p).
  Local Notation count := (exact_state γ η κ δ p).
  Local Notation whole := (runtime γ η κ δ p).

  Local Notation source w x := (object_at (heap w) slot (record p x)).
  Local Notation root_set rs err := (with_indicator rs err).
  Local Notation table x h xs := (dictionary_fact γ κ x 1 h xs).

  (* The proxy keeps its source marked even if the caller has released
     its own reference to the dictionary. *)
  Lemma marked w rs err x :
    source w x -> hold slot -∗ count w rs err -∗
    ⌜x ∈ mark (heap w) (root_set rs err)⌝.
  Proof.
    iIntros (Hx) "Hproxy [Hs _]".
    iDestruct (root_present with "Hs Hproxy") as %Hroot.
    iDestruct "Hs" as "(%Hclosed & %Hrooted & _)".
    iPureIntro. apply (mark_exact _ _ Hclosed Hrooted).
    exact (reaches_target p w _ _ Hx Hroot).
  Qed.

  Definition view := read_dictionary γ η κ (rows p).

  Lemma borrowed_rows w rs err x :
    source w x -> hold slot -∗ count w rs err -∗
    run view slot (λ observed, ⌜observed = stored_entries w x⌝ ∗ hold slot ∗ count w rs err)%I.
  Proof.
    iIntros (Hx) "Hproxy Hw".
    iApply (inspect γ η κ δ keep (rows p) slot w rs err with "Hw").
    iIntros "Hw". iFrame. iPureIntro. by rewrite /rows (recorded p w slot x Hx).
  Qed.

  Lemma observe w rs err x :
    source w x -> hold slot -∗ count w rs err ==∗
    ∃ observed, ⌜observed = stored_entries w x⌝ ∗ hold slot ∗ count w rs err.
  Proof.
    iIntros (Hx) "Hproxy Hw".
    iPoseProof (borrowed_rows w rs err x Hx with "Hproxy Hw") as "H".
    by iApply (realize_read_dictionary γ η κ (rows p) slot).
  Qed.

  (* The holder of the dictionary can delete an entry. The read-only
     proxy does not grant this permission. Both released references
     are returned to the graph before the next observation. *)
  Lemma delete equal w rs err x h xs key resident old :
    source w x -> find_cell equal key xs = Some (resident,old) ->
    let remaining := remove_cell equal key xs in
    let later := put_dictionary w x h remaining in
    count w rs err -∗ table x h xs ==∗
      count later rs err ∗ table x h remaining ∗
      ⌜source later x /\ rows p later slot = Some (live_entries remaining) /\
        (no_incoming (heap w) slot -> no_incoming (heap later) slot)⌝.
  Proof.
    iIntros (Hsource Hfind remaining later) "Hw Hx".
    rewrite /exact_state !storage /resources /room Hsource.
    iDestruct "Hw" as "(Hs & He & Hbad & Hoom & %Hfree & Hproxy & _)".
    iDestruct (dictionary_lookup with "Hs Hx") as %Hrow.
    have Hne : slot ≠ x.
    { intros Heq. rewrite -Heq (proj2 Hfree) in Hrow. discriminate. }
    have Hnext : source later x.
    { by rewrite /object_at /heap /later /= lookup_insert_ne. }
    have Houtside : external_record later slot.
    { by rewrite /external_record /later /= lookup_insert_ne. }
    iAssert ⌜dict_consistent w⌝%I as %Hdict.
    { by iDestruct "Hs" as "(_ & _ & $)". }
    have Hdrop : ∀ (base : gmultiset Id) y, (base ⊎ {[+ y +]}) ∖ {[+ y +]} = base.
    { intros. multiset_solver. }
    iMod (delete_dictionary_item equal γ η κ w _ x h xs key resident old Hfind
      with "Hs Hx") as "(Hs & Hx & Hk & Hv)".
    iMod (release_dictionary_root with "Hs Hv") as "Hs".
    iEval (rewrite Hdrop) in "Hs".
    iMod (release_dictionary_root with "Hs Hk") as "Hs".
    iEval (rewrite Hdrop) in "Hs".
    iModIntro. iFrame "Hx". iSplitL.
    - iFrame "Hs He Hbad Hoom". rewrite Hnext. iFrame. iSplit; first done.
      iPureIntro. by exists x.
    - iPureIntro. split; first done. split.
      + exact (rows_updated p w x h remaining Hne Hsource).
      + exact (delete_isolated equal w slot x h xs key Hrow Hdict).
  Qed.
End Projection.
