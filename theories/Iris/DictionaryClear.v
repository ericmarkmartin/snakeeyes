From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Objects Collections SequenceStorage
  DictWalk DictStorage DictionaryClear.
From SnakeEyes.Iris Require Import Contract CollectionCall Collections LengthConversion Loan
  Ownership SequenceStorage DictStorage GraphHandles DictionaryState Realization
  DictRealization ReleaseAll.
Require SnakeEyes.Iris.CollisionStorage.

Section Interface.
  Context `{Countable Id} {Σ : gFunctors} {Handle : Type}.
  Local Notation state := (dictionary_world Id).
  Variable release : Id -> option Id -> state -> state -> Prop.
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.

  Definition precise := clear_spec runtime receiver
    (λ w x, is_Some (stored_entries w x)) (trace release).

  Lemma public entry :
    precise entry -∗ dict_clear_spec (model release base) runtime receiver entry.
  Proof.
    iIntros "#H !>" (p x w Hvalid) "Hp Hw".
    iPoseProof ("H" $! p x w with "[] Hp Hw") as "Hspec"; first done.
    iApply (run_wand with "Hspec"). iIntros (_) "[$ Hclear]".
    iDestruct "Hclear" as (last Htrace) "Hw". iExists last. iFrame.
    iPureIntro. by apply trace_clear.
  Qed.
End Interface.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Local Notation state := (dictionary_world Id).
  Local Notation world := (dictionary_runtime γ η κ δ target exc).
  Local Notation detach := (CollisionStorage.detach γ η κ).
  Variable release : Id -> option Id -> state -> state -> Prop.
  Variable drop : binding Σ Id unit.
  Definition receiver h x := (⌜x = target⌝ ∗ graph_handle γ h x)%I.
  Definition entry := loan_binding detach (drain_binding drop).

  Lemma realize_clear : realizable drop -> realizable entry.
  Proof.
    intros Hdrop. apply realize_loan; [apply CollisionStorage.realize_detach|].
    by apply realize_drain.
  Qed.

  Lemma run_clear w :
    drop_value_spec world (root γ) release drop -∗ world w None -∗
    run entry target (λ _, ∃ after, ⌜trace release target w after⌝ ∗ world after None)%I.
  Proof.
    iIntros "#Hdrop Hw". iEval (rewrite state_storage) in "Hw".
    iDestruct "Hw" as (rs h xs) "(Hs & Hd & He & Hv)".
    iDestruct (dictionary_lookup with "Hs Hd") as %Htable.
    iExists w,rs,h,xs. iFrame "Hs Hd". iIntros (more) "Hs Hd Hrefs".
    iPoseProof (run_release_all world (root γ) release drop (cell_refs xs)
      None (put_dictionary w target h []) with "Hdrop Hrefs [Hs Hd He Hv]") as "H".
    { rewrite state_storage. iExists more,h,[]. by iFrame. }
    iApply (run_wand (drain_binding drop) with "H"). iIntros (_) "H".
    iDestruct "H" as (last Hrelease) "Hw". iExists last. iFrame.
    iPureIntro. by exists h,xs.
  Qed.

  Lemma clear_ok :
    drop_value_spec world (root γ) release drop -∗ precise release world receiver entry.
  Proof.
    iIntros "#Hdrop !>" (h x w _) "[-> [-> Hx]] Hw".
    iPoseProof (run_clear w with "Hdrop Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (_) "H". by iFrame.
  Qed.

End Storage.

Section Deferred.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Local Notation state := (dictionary_world Id).
  Local Notation world := (dictionary_runtime γ η κ δ target exc).

  Lemma deferred_ok :
    ⊢ precise (action (λ _ w, w)) world (receiver γ target)
      (entry γ η κ (drop_input γ)).
  Proof.
    iApply (clear_ok γ η κ δ target exc (λ _ _ before after, after = before) (drop_input γ)).
    iApply deferred_drop.
  Qed.
End Deferred.
