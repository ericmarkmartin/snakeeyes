From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictWalk DictStorage
  IdentityTable DictStorageUpdate.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage DictStorage Realization.

Section Exchange.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Implicit Types (key x : Id) (old next : option Id) (rs : gmultiset Id)
    (w : dictionary_world Id) (xs : cells Id) (header : sequence_header Id).

  (* Incoming (old,next) becomes outgoing (next,old). On replacement
     the key stays in the table. A deletion returns both references.
     Repeated identities occupy distinct slots in the root multiset. *)
  Definition transfer key old next : iProp Σ :=
    match old,next with
    | _,None => emp%I
    | None,Some v => (root γ key ∗ root γ v)%I
    | Some _,Some v => root γ v
    end.

  Definition exchange_roots rs key old next :=
    match old,next with
    | None,None => rs
    | None,Some v => (rs ∖ {[+ key +]}) ∖ {[+ v +]}
    | Some previous,None => rs ⊎ {[+ key +]} ⊎ {[+ previous +]}
    | Some previous,Some v => (rs ⊎ {[+ previous +]}) ∖ {[+ v +]}
    end.

  Definition previous_cell key old xs :=
    find_cell identity_key key xs = option_map (λ v, (key,v)) old.

  Lemma exchange_cells w rs x header xs key old next :
    previous_cell key old xs -> old ≠ next ->
    dictionary_store γ η κ w rs -∗ dictionary_fact γ κ x 1 header xs -∗
    transfer key old next ==∗
    dictionary_store γ η κ (put_dictionary w x header (edit key next xs))
      (exchange_roots rs key old next) ∗
    dictionary_fact γ κ x 1 header (edit key next xs) ∗ transfer key next old.
  Proof.
    iIntros (Hfound Hchange) "Hs Hx Hrefs".
    iDestruct (dictionary_live with "Hs Hx") as %Hlive.
    destruct old as [before|],next as [value|]; last contradiction.
    - iDestruct (dictionary_root_live with "Hs Hrefs") as %Hvalue.
      destruct (pair_in_refs xs key before (proj2 (found_resident identity_key key xs key before Hfound)))
        as [Hkey Hold].
      iMod (acquire_dictionary_root _ _ _ _ _ before (Hlive _ Hold) with "Hs") as "[Hs Hold]".
      iMod (DictStorage.update_cells _ _ _ _ _ _ _ _ (edit key (Some value) xs)
        with "Hs Hx") as "[Hs Hx]".
      { intros y Hy. apply put_refs in Hy as [->|[->|Hy]]; auto. }
      iMod (release_dictionary_root with "Hs Hrefs") as "Hs".
      iModIntro. by iFrame.
    - iMod (delete_dictionary_item identity_key _ _ _ _ _ _ _ _ key key before Hfound
        with "Hs Hx") as "(Hs & Hx & Hkey & Hold)". iModIntro. by iFrame.
    - iDestruct "Hrefs" as "[Hk Hv]".
      iDestruct (dictionary_root_live with "Hs Hk") as %Hkey.
      iDestruct (dictionary_root_live with "Hs Hv") as %Hvalue.
      iMod (DictStorage.update_cells _ _ _ _ _ _ _ _ (edit key (Some value) xs)
        with "Hs Hx") as "[Hs Hx]".
      { intros y Hy. apply put_refs in Hy as [->|[->|Hy]]; auto. }
      iMod (release_dictionary_root with "Hs Hk") as "Hs".
      iMod (release_dictionary_root with "Hs Hv") as "Hs".
      iModIntro. by iFrame.
  Qed.

  Definition exchange : binding Σ (Id * Id * option Id * option Id) unit.
  Proof.
    refine {| run := λ a Φ, let '(x,key,old,next) := a in
      if bool_decide (old = next) then Φ tt else
      (∃ w rs header xs, ⌜previous_cell key old xs⌝ ∗ dictionary_store γ η κ w rs ∗
        dictionary_fact γ κ x 1 header xs ∗ transfer key old next ∗
        (dictionary_store γ η κ (put_dictionary w x header (edit key next xs))
            (exchange_roots rs key old next) -∗
          dictionary_fact γ κ x 1 header (edit key next xs) -∗
          transfer key next old -∗ Φ tt))%I |}.
    iIntros ([[[x key] old] next] Φ Ψ) "H Hk". case_bool_decide; first by iApply "Hk".
    iDestruct "H" as (w rs header xs) "(%Hfound & Hs & Hx & Hrefs & H)".
    iExists w,rs,header,xs. iFrame. iSplit; first done.
    iIntros "Hs Hx Hrefs". iApply "Hk". by iApply ("H" with "Hs Hx Hrefs").
  Defined.

  Lemma realize_exchange : realizable exchange.
  Proof.
    iIntros ([[[x key] old] next] Φ) "H".
    rewrite /exchange /=. case_bool_decide as Hchange; first by iExists tt.
    iDestruct "H" as (w rs header xs) "(%Hfound & Hs & Hx & Hrefs & Hk)".
    iMod (exchange_cells _ _ _ _ _ _ _ _ Hfound Hchange with "Hs Hx Hrefs") as "(Hs & Hx & Hrefs)".
    iModIntro. iExists tt. by iApply ("Hk" with "Hs Hx Hrefs").
  Qed.

  Lemma run_exchange w rs x header xs key old next (Φ : unit -> iProp Σ) :
    previous_cell key old xs -> old ≠ next ->
    dictionary_store γ η κ w rs -∗ dictionary_fact γ κ x 1 header xs -∗
    transfer key old next -∗
    (dictionary_store γ η κ (put_dictionary w x header (edit key next xs))
        (exchange_roots rs key old next) -∗
      dictionary_fact γ κ x 1 header (edit key next xs) -∗ transfer key next old -∗ Φ tt) -∗
    run exchange (x,key,old,next) Φ.
  Proof.
    iIntros (Hfound Hchange) "Hs Hx Hrefs Hk".
    rewrite /exchange /= (bool_decide_false _ Hchange).
    iExists w,rs,header,xs. by iFrame.
  Qed.
End Exchange.
