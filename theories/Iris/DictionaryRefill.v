From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Objects Collections SequenceStorage
  DictWalk DictStorage DictionaryClear.
From SnakeEyes.Iris Require Import Contract CollectionCall Collections LengthConversion Loan
  Ownership SequenceStorage DictStorage GraphHandles DictionaryState Realization
  DictRealization ReleaseAll.
Require SnakeEyes.Iris.CollisionStorage.
From SnakeEyes.Runtime Require Import DictionaryRefill.
From SnakeEyes.Iris Require Import DictionaryClear.

Section Refill.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Local Notation state := (dictionary_world Id).
  Local Notation world := (dictionary_runtime γ η κ δ target exc).
  Variable wake : Id -> bool.
  Local Notation store := (dictionary_store γ η κ).
  Local Notation hold := (root γ).
  Local Notation fact := (dictionary_fact γ κ target 1).
  Local Notation respond := (refill target wake).
  Local Notation react := (step target wake).

  (* The reference being released stays live through the callback.
     Installing both edges borrows the same root twice, then consumes
     exactly one occurrence when the callback returns. *)
  Definition drop : binding Σ Id unit.
  Proof.
    refine {| run := λ y Φ, (∃ w rs h xs, store w rs ∗ fact h xs ∗ hold y ∗
      (∀ next ys, store (respond y w h xs) next -∗ fact h ys -∗ Φ tt))%I |}.
    iIntros (y Φ Ψ) "H Hk". iDestruct "H" as (w rs h xs) "(Hs & Hd & Hy & H)".
    iExists w,rs,h,xs. iFrame. iIntros (next ys) "Hs Hd".
    iApply "Hk". by iApply ("H" with "Hs Hd").
  Defined.

  Lemma realize_drop : realizable drop.
  Proof.
    iIntros (y Φ) "H". iDestruct "H" as (w rs h xs) "(Hs & Hd & Hy & Hk)".
    rewrite /refill. destruct (enabled wake y xs) eqn:Hactive.
    - rewrite /enabled andb_true_iff bool_decide_eq_true in Hactive.
      destruct Hactive as [_ ->]. iDestruct (dictionary_root_live with "Hs Hy") as %Hlive.
      iMod (put_dictionary_item (λ a b : Id, bool_decide (a = b)) γ η κ w rs target
        h [] false y y Hlive Hlive with "Hs Hd") as (next) "(Hs & Hd & _)".
      iMod (release_dictionary_root with "Hs Hy") as "Hs".
      iModIntro. iExists tt. by iApply ("Hk" with "Hs Hd").
    - iMod (release_dictionary_root with "Hs Hy") as "Hs".
      iModIntro. iExists tt. by iApply ("Hk" with "Hs Hd").
  Qed.

  Lemma respond_ok : ⊢ drop_value_spec world hold (action react) drop.
  Proof.
    iIntros "!>" (y err w) "Hy Hw". iEval (rewrite state_storage) in "Hw".
    iDestruct "Hw" as (rs h xs) "(Hs & Hd & He & Hv)".
    iDestruct (dictionary_lookup with "Hs Hd") as %Hrow.
    iExists w,rs,h,xs. iFrame "Hs Hd Hy". iIntros (next ys) "Hs Hd".
    iExists (respond y w h xs). iSplit.
    - iPureIntro. by rewrite /action (current _ _ _ _ _ _ Hrow).
    - rewrite state_storage. iExists next,h,ys. by iFrame.
  Qed.

  Definition clearing := entry γ η κ drop.

  Lemma realize_clearing : realizable clearing.
  Proof. apply realize_clear, realize_drop. Qed.

  Lemma clearing_ok : ⊢ precise (action react) world (receiver γ target) clearing.
  Proof.
    iApply (clear_ok γ η κ δ target exc _ drop). iApply respond_ok.
  Qed.
End Refill.
