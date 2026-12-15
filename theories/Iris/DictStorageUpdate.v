From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number SequenceStorage
  DictWalk DictStorage Mutation HashProbe ProbeStorage DictUpdate IdentityTable DictStorageUpdate.
From SnakeEyes.Iris Require Import Contract Effects Ownership SequenceStorage DictStorage
  GraphHandles GraphIndicator GraphRoots Realization DictionaryState HashProbe DictUpdate
  Argument Loan WriteLoan DictStorageRead DictExchange.
Require SnakeEyes.Iris.Subscript.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Local Notation state := (dictionary_world Id).
  Local Notation hash := (hash_value maximum).
  Local Notation m := (updates target exc common).
  Local Notation runtime := (dictionary_runtime γ η κ δ target exc).
  Local Notation hold := (root γ).

  Definition insert : binding Σ (Id * Id * Id * hash) (api_result unit Id).
  Proof.
    refine {| run := λ a Φ, run (exchange γ η κ) (a.1.1.1,a.1.1.2,None,Some a.1.2)
      (λ _, Φ (Returned tt)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition replace := reindex_binding (exchange γ η κ)
    (λ a : Id * Id * Id * option Id, (a.1.1.1,a.1.1.2,Some a.1.2,a.2)).

  Lemma fresh_row x key v h w :
    addable m x key v h w -> x = target /\ search_rows w x key = None.
  Proof.
    intros [(start & [Hx _] & Hsearch)|(start & [Hx _] & Hsearch)];
      split; try done;
      apply (requested target exc common start x key (Some v)) in Hsearch as [Hrequest ->];
      rewrite /request in Hrequest;
      destruct (shortcut m x (Some v) start) eqn:He; try discriminate.
    - by eapply empty_miss.
    - by injection Hrequest as _ <-.
  Qed.

  Lemma active_row x resident old w :
    allowed target w x ->
    active_pair (HashProbe.contents (direct exc common) Dictionary w x) (resident,old) ->
    x = target /\ search_rows w x resident = Some (resident,old).
  Proof.
    intros [-> (header & xs & Hx & Hunique)] Hactive. split; first done.
    change (active_pair (layout common (slots w target)) (resident,old)) in Hactive.
    rewrite /layout (known_slots _ _ _ _ Hx) active_entries in Hactive.
    rewrite /search_rows (known_slots _ _ _ _ Hx). by apply unique_found.
  Qed.

  Lemma exchange_current key old next w (Φ : unit -> iProp Σ) :
    search_rows w target key = option_map (λ v, (key,v)) old -> old ≠ next ->
    runtime w None -∗ transfer γ key old next -∗
    (runtime (install target key next w) None -∗ transfer γ key next old -∗ Φ tt) -∗
    run (exchange γ η κ) (target,key,old,next) Φ.
  Proof.
    iIntros (Hfound Hchange) "Hw Hrefs Hk".
    iEval (rewrite state_storage) in "Hw".
    iDestruct "Hw" as (rs header xs) "(Hs & Hx & Hexc & He)".
    iDestruct (dictionary_lookup with "Hs Hx") as %Hx.
    rewrite /search_rows (known_slots _ _ _ _ Hx) in Hfound.
    iApply (run_exchange _ _ _ _ _ _ _ _ _ _ _ _ Hfound Hchange with "Hs Hx Hrefs").
    iIntros "Hs Hx Hrefs". iApply ("Hk" with "[Hs Hx Hexc He] Hrefs").
    rewrite /install Hx state_storage. iExists _,header,_. by iFrame.
  Qed.

  Lemma insert_correct : ⊢ add_spec m runtime hold insert.
  Proof.
    iIntros "!>" (x key v h w Hready) "Hx Hrefs Hw".
    destruct (fresh_row _ _ _ _ _ Hready) as [-> Hfresh].
    iApply (exchange_current key None (Some v) _ _ Hfresh ltac:(discriminate)
      with "Hw Hrefs").
    iIntros "Hw _". iExists (install target key (Some v) w). by iFrame.
  Qed.

  Lemma replace_correct : ⊢ change_spec m runtime hold replace.
  Proof.
    iIntros "!>" (x resident old value w Hvalid Hhit) "Hx Hrefs Hw".
    destruct (active_row _ _ _ _ Hvalid Hhit) as [-> Hfound].
    destruct (decide (Some old = value)) as [<-|Hne].
    - rewrite /replace /reindex_binding /exchange /= bool_decide_true; last done.
      iExists w. iFrame. iPureIntro. by rewrite /change bool_decide_true.
    - iApply (exchange_current resident (Some old) value _ _ Hfound Hne with "Hw [Hrefs]").
      { by destruct value. }
      iIntros "Hw Hrefs". iExists (install target resident value w). iFrame "Hx Hw".
      iSplit.
      + iPureIntro. rewrite /change bool_decide_false; [done|congruence].
      + by destruct value.
  Qed.

  Definition storage_commit := commit_binding insert (reject_missing γ δ exc) replace.
  Definition storage_update := update_binding (retain_inputs γ) (storage_search γ η κ common)
    storage_commit (drop_input γ).

  Lemma storage_commit_correct : ⊢ commit_spec m runtime hold storage_commit.
  Proof.
    iApply (implement_commit m runtime hold _ _ _ (safe_hash target exc common)
      (safe_compare target exc common) with "[] [] []").
    - iApply insert_correct.
    - iApply missing_correct.
    - iApply replace_correct.
  Qed.

  Lemma storage_update_correct :
    ⊢ write_entry_spec (writes target exc common) DictWrite runtime hold storage_update.
  Proof.
    have Hretain : retain_safe m by intros x key v w ready Hvalid Hsame;
      change (ready = w) in Hsame; subst ready.
    iApply (implement_update m runtime hold fallback _ _ _ _ Hretain with "[] [] [] []").
    - iApply retain_correct.
    - iApply search_correct.
    - iApply storage_commit_correct.
    - iApply deferred_drop.
  Qed.

  Definition set_entry := reindex_binding storage_update Subscript.set_arguments.
  Definition delete_entry := reindex_binding storage_update Subscript.delete_arguments.

  Lemma set_correct :
    ⊢ Iris.Mutation.set_spec runtime (graph_handle γ) (writes target exc common)
      DictWrite set_entry.
  Proof.
    iApply (export_set (writes target exc common) DictWrite runtime hold
      (graph_handle γ) identity_binding storage_update with "[] []").
    - iApply logical_loan.
    - iApply storage_update_correct.
  Qed.

  Lemma delete_correct :
    ⊢ Iris.Mutation.delete_spec runtime (graph_handle γ) (writes target exc common)
      DictWrite delete_entry.
  Proof.
    iApply (export_delete (writes target exc common) DictWrite runtime hold
      (graph_handle γ) identity_binding storage_update with "[] []").
    - iApply logical_loan.
    - iApply storage_update_correct.
  Qed.
End Storage.
