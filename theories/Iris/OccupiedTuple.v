From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Construction
  SequenceStorage SequenceProducts OccupiedTuple.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.

Section Occupied.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)} {E : Type}.
  Variable γ : object_names.
  Variable η : gname.
  Variable effects : sequence_effects Id E.
  Local Notation model := (storage_construction effects).
  Local Notation arrays := (storage_arrays effects).
  Local Notation hdr := (fresh_header effects TuplePayload).
  Local Notation ready x xs := (builder γ η x hdr TuplePayload (Some <$> xs)).
  Local Notation stage := (OccupiedTuple.complete effects).
  Local Notation store := (sequence_store γ η).
  Implicit Types (w : sequence_world Id) (x old y : Id) (xs : list Id) (roots : gmultiset Id).

  (* An occupied slot hands its previous edge to the release continuation
     as a temporary root. The graph, row token and read all agree on
     the replacement before that continuation starts. *)
  Lemma replace w roots x xs i old y :
    at_index xs i = Some old ->
    let ys := replace_at xs i y in
    let before := stage w x xs in
    let mid := stage w x ys in
    store before roots -∗ ready x xs -∗ root γ y ==∗
    store mid (exchanged roots y (Some old)) ∗ ready x ys ∗ root γ old ∗
    ⌜contents arrays TuplePayload mid x = Some ys ∧
      effect_at (λ u, array_read arrays ys u i) mid (Returned y) mid⌝ ∗
    ⌜forall after, on_item_release effects old mid after ->
      fill model TuplePayload x (Some <$> xs) i y before (Some <$> ys) (Returned tt) after⌝.
  Proof.
    iIntros (Hi ys before mid) "Hs Hb Hy".
    iMod (fill_builder effects γ η before roots x hdr TuplePayload _ i y _ (slot_at _ _ _ Hi)
      with "Hs Hb Hy") as "(Hs & Hb & Hold & %Hfinish)".
    iEval (rewrite replace_full /before /OccupiedTuple.complete put_again) in "Hs".
    iEval (rewrite replace_full) in "Hb".
    rewrite replace_full /before /OccupiedTuple.complete put_again in Hfinish.
    iModIntro. iFrame "Hs Hb Hold". iSplit; last done.
    iPureIntro. by eapply installed.
  Qed.

  (* A possible observer retains what it reads, then consumes the
     displaced root. The extra root for the new value exactly offsets
     the input reference stolen by the store, including aliases. *)
  Lemma retain_observed w roots x xs i old y :
    at_index xs i = Some old ->
    let ys := replace_at xs i y in
    let before := stage w x xs in
    let mid := stage w x ys in
    on_item_release effects old mid mid ->
    store before roots -∗ ready x xs -∗ root γ y ==∗
    store mid roots ∗ ready x ys ∗ root γ y ∗
    ⌜fill model TuplePayload x (Some <$> xs) i y before (Some <$> ys) (Returned tt) mid ∧
      array_read arrays ys mid i (Returned y) mid⌝.
  Proof.
    iIntros (Hi ys before mid Hsame) "Hs Hb Hy".
    iAssert (⌜y ∈ roots⌝)%I as %Hin.
    { iDestruct "Hs" as "(_ & Hstore & _)". by iApply (root_present with "Hstore Hy"). }
    iMod (replace w roots x xs i old y Hi with "Hs Hb Hy")
      as "(Hs & [Hx Hd] & Hold & [_ %Hread] & %Hfinish)".
    iDestruct (payload_live with "Hs Hd") as %Hlive.
    have Hnew : live (sequence_heap mid) y.
    { apply (proj1 (full_slots_live mid ys) Hlive). apply (index_member ys i).
      by eapply replacement_visible. }
    iMod (root_from_sequence _ _ _ _ _ Hnew with "Hs") as "[Hs Hy]".
    iMod (release_sequence_root with "Hs Hold") as "Hs".
    have Hroots : (exchanged roots y (Some old) ⊎ {[+ y +]}) ∖ {[+ old +]} = roots.
    { unfold exchanged. multiset_solver. }
    iEval (rewrite Hroots) in "Hs". iModIntro. iFrame.
    iPureIntro. split; first by apply Hfinish. by apply Hread.
  Qed.
End Occupied.
