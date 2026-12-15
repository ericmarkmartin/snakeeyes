From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number SequenceStorage DictStorage
  Lookup IdentityTable DictStorageUpdate DictStorageLookup.
From SnakeEyes.Iris Require Import Contract Ownership Reference GraphHandles DictionaryState Dictionary
  DictStorageLookup DictStorageReference DictStorageUpdate DictRealization DictExample DictTake
  RealizePublication DictLookupRealization.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Local Notation valid := (allowed target).
  Local Notation reads := (dictionary_reads target exc common).
  Local Notation receive := (graph_handle γ).
  Local Notation denotes := (@eq (option Id)).
  Local Notation address := (λ (_ : dictionary_world Id) (x : Id), x).
  Local Notation live_at := (λ w : dictionary_world Id, live (heap w)).
  Local Notation change := (writes target exc common).
  Local Notation remove := (delete_entry γ η κ δ exc common).
  Local Notation item := (λ out : api_result (option Id) Id, (encode_result id None out).1).
  Local Notation runtime := (dictionary_runtime γ η κ δ target exc).
  Local Notation hold := (root γ).

  Definition extracted x key w :=
    (hold x ∗ hold key ∗ indicator_root γ id (value_at w x key) ∗
      runtime (result_world w x key None) None)%I.

  Lemma complete x key w v :
    take_post reads change deferred_release runtime receive receive denotes x key x key w v -∗
    extracted x key w.
  Proof.
    iIntros "([_ Hx] & [_ Hk] & H)".
    iDestruct "H" as (out after Hrun) "[Hr Hw]".
    apply (extract_exact target exc common w x key) in Hrun as [-> ->].
    iDestruct (reference_exact with "Hr") as "[_ Hr]". by iFrame.
  Qed.

  (* A strong lookup yields a distinct caller root before the edge
     disappears. On a miss the deletion branch is skipped. *)
  Lemma perform_take x key w :
    valid w x -> hold x -∗ hold key -∗ runtime w None ==∗ extracted x key w.
  Proof.
    iIntros (Hx) "Hx Hk Hw".
    iPoseProof (run_take reads change deferred_release runtime receive receive denotes None
      (reference γ η κ common) remove (graph_drop γ) x key x key w eq_refl Hx
      (valid_after_lookup target exc common w x key Hx) with "[] [] [] [Hx] [Hk] Hw") as "H".
    { iApply reference_correct. }
    { iApply delete_correct. }
    { iApply release_correct. }
    { by iFrame. }
    { by iFrame. }
    iMod (run_status_output denotes receive optional_status item _ (x,key) _
      (realize_reference γ η κ common) with "H") as (out v) "[Hr H]".
    iSpecialize ("H" $! v with "Hr").
    destruct out as [[obj|]|e]; [|by iApply complete|by iApply complete].
    iMod (realize_delete γ η κ δ exc common (x,key) _ with "H") as ([u|e]) "H".
    - by iApply complete.
    - iMod (realize_drop γ v _ with "H") as (_) "H". by iApply complete.
  Qed.

  Lemma perform_contains x key w :
    valid w x -> hold x -∗ hold key -∗ runtime w None ==∗
    ∃ out : api_result bool Id, ⌜out = Returned (has_key w x key)⌝ ∗ hold x ∗ hold key ∗
      runtime w (pending out).
  Proof.
    iIntros (Hvalid) "Hx Hk Hw".
    iPoseProof (contains_correct γ η κ δ target exc common) as "#Hcontains".
    iPoseProof ("Hcontains" $! x key x key w with "[] [Hx] [Hk] Hw") as "H"; try done.
    { by iFrame. }
    { by iFrame. }
    iMod (realize_contains γ η κ common (x,key) _ with "H") as (out) "H".
    iDestruct "H" as (after Hrun) "[[[_ Hx] [_ Hk]] Hw]".
    apply (contains_at target exc common w x key) in Hrun as [-> ->].
    iModIntro. iExists (Returned (has_key w x key)). by iFrame.
  Qed.

  Lemma perform_promote x key w :
    valid w x -> hold x -∗ hold key -∗ runtime w None ==∗
    hold x ∗ hold key ∗ indicator_root γ id (value_at w x key) ∗ runtime w None.
  Proof.
    iIntros (Hvalid) "Hx Hk Hw".
    iPoseProof (run_promote reads runtime receive receive denotes live_at address
      (borrow γ η κ common) (graph_pin γ) x key x key w Hvalid
      with "[] [] [Hx] [Hk] Hw") as "H".
    { iApply borrow_correct. }
    { iApply promote_correct. }
    { by iFrame. }
    { by iFrame. }
    iMod (realize_borrow γ η κ common (x,key) _ with "H") as (v) "H".
    iMod (realize_pin γ v _ with "H") as (r) "H".
    iDestruct "H" as "([_ Hx] & [_ Hk] & H)".
    iDestruct "H" as (out after Hrun) "[Hr Hw]".
    apply (value_exact target exc common w x key) in Hrun as [-> ->].
    iDestruct (reference_exact with "Hr") as "[_ Hr]". by iFrame.
  Qed.

  (* Insert, promote, take, then retry the missing key. The two strong
     results are independent roots even when an argument aliases v. *)
  Lemma install_promote_take x key v w :
    valid w x -> hold x -∗ hold key -∗ hold v -∗ runtime w None ==∗
    ∃ final, hold x ∗ hold key ∗ hold v ∗ hold v ∗ hold v ∗ runtime final None ∗
      ⌜valid final x /\ value_at final x key = None⌝.
  Proof.
    iIntros (Hvalid) "Hx Hk Hv Hw".
    iMod (perform γ η κ δ target exc common x key (Some v) w Hvalid
      with "Hx Hk Hv Hw") as "(Hx & Hk & Hv & Hw)".
    set mid := result_world w x key (Some v).
    have Hmid := result_valid target w x key (Some v) Hvalid.
    have Hstored : value_at mid x key = Some v.
    { rewrite /value_at /mid (result_read target w x key (Some v) Hvalid). done. }
    iMod (perform_promote x key mid Hmid with "Hx Hk Hw") as "(Hx & Hk & Hfirst & Hw)".
    iMod (perform_take x key mid Hmid with "Hx Hk Hw") as "(Hx & Hk & Hsecond & Hw)".
    iEval (rewrite Hstored) in "Hfirst". iEval (rewrite Hstored) in "Hsecond".
    set final := result_world mid x key None.
    have Hfinal := result_valid target mid x key None Hmid.
    have Hgone : search_rows final x key = None := result_read target mid x key None Hmid.
    have Hmiss : value_at final x key = None by rewrite /value_at Hgone.
    have Hsame : result_world final x key None = final by rewrite /result_world Hgone.
    iMod (perform_take x key final Hfinal with "Hx Hk Hw") as "(Hx & Hk & _ & Hw)".
    iEval (rewrite Hsame) in "Hw". iModIntro. iExists final. by iFrame.
  Qed.
End Storage.
