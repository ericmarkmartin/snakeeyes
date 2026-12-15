From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictStorage.
From SnakeEyes.Iris Require Import Contract Ownership GraphRoots CountedGraph SequenceStorage
  DictStorage DictionaryState StorageRead.

(* Keep the exact base root multiset across a table read. The indicator
   and tables each retain their own authority. A caller can frame extra
   reserves and facts for classes with separate storage. *)
Section Count.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Local Notation state := (dictionary_world Id).
  Local Notation tables := (dictionary_store γ η κ).
  Variable resources : state -> iProp Σ.

  Definition table_resources (w : state) :=
    (⌜consistent (sequence_part w)⌝ ∗ ghost_map_auth η 1 (payloads (sequence_part w)) ∗
      ghost_map_auth κ 1 (dictionaries w) ∗ ⌜dict_consistent w⌝ ∗ resources w)%I.

  Definition counted := counted_state γ δ heap table_resources.

  Lemma storage w rs err :
    counted w rs err ⊣⊢ tables w (with_indicator rs err) ∗ error_slot γ δ err ∗ resources w.
  Proof.
    rewrite /counted /counted_state /table_resources /dictionary_store /sequence_store.
    iSplit.
    - iIntros "(Hs & He & Hseq & Hp & Hm & Hd & Hr)". by iFrame.
    - iIntros "(((Hseq & Hs & Hp) & Hm & Hd) & He & Hr)". by iFrame.
  Qed.

  Lemma inspect {A B} (project : state -> A -> B) arg w rs err (Φ : B -> iProp Σ) :
    counted w rs err -∗ (counted w rs err -∗ Φ (project w arg)) -∗
    run (read_dictionary γ η κ project) arg Φ.
  Proof.
    rewrite storage. iIntros "[Hs Hrest] Hk".
    iApply (run_storage_read tables (λ w a, Some (project w a)) w _ arg _
      Φ eq_refl with "Hs"). iIntros "Hs". iApply "Hk". by iFrame.
  Qed.

  Lemma root_current w rs err x :
    counted w rs err -∗ root γ x -∗ ⌜live (heap w) x⌝.
  Proof. rewrite storage. iIntros "[Hs _] Hx". by iApply (dictionary_root_live with "Hs Hx"). Qed.

  Lemma closed w rs err : counted w rs err -∗ ⌜heap_closed (heap w)⌝.
  Proof. iIntros "[Hs _]". by iApply (store_closed with "Hs"). Qed.

  Lemma absent w rs err x :
    heap w !! x = None -> counted w rs err -∗ ⌜x ∉ with_indicator rs err⌝.
  Proof.
    iIntros (Hfresh) "[(_ & %Hrooted & _) _]". iPureIntro. intros Hin.
    destruct (Hrooted x Hin) as [d Hd]. rewrite /object_at Hfresh in Hd. discriminate.
  Qed.
End Count.
