From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result LastRoot Weakrefs WeakStorage
  WeakHandoff WeakFrame CacheTraceback.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap WeakStorage
  WeakHandoff WeakFrame.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Runtime.CachePairScene.

Definition hooks : weak_hooks nat nat :=
  {| weak_class := λ _, 0; none_id := CacheScene.none_value;
     supports_weak := λ _ x, x = module_id; is_callable := λ _ _, False;
     on_create_error := λ _ _ _ _ _ _, False; on_invalid_weak := λ _ _ _ _ _, False |}.

Local Notation weak := (stored_weak hooks).
Local Notation read w value :=
  (read_weak weak AcquireTarget observer w (Returned value) w).

Section Trace.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat)}.
  Local Notation hold γ := (root γ).
  Local Notation item γ x := (object_fact γ x 1 plain).
  Local Notation slots γ xs := (object_fact γ frame 1 (record xs)).

  (* Keep all handles separate from internal graph edges. The error
     occurrence survives the transfer from pending to caught state. *)
  Definition observers γ κ :=
    (hold γ CacheScene.primary ∗ hold γ CachePairScene.key ∗ hold γ error_id ∗
      hold γ observer ∗ weak_origin κ observer WeakRef module_id)%I.

  Definition protected γ κ dupe rs :=
    (weak_store γ κ (saved dupe) rs ∗ item γ module_id ∗
      slots γ (locals dupe) ∗ item γ marker ∗ observers γ κ)%I.

  Definition parked γ κ dupe := protected γ κ dupe retained.

  Lemma setup dupe :
    ⊢ |==> ∃ γ κ, weak_store γ κ (saved dupe) (retained ⊎ {[+ module_id +]}) ∗
      hold γ module_id ∗ item γ module_id ∗ slots γ (locals dupe) ∗
      item γ marker ∗ observers γ κ.
  Proof.
    set h := installed (locals dupe).
    iMod (bootstrap_graph h (raised ⊎ {[+ module_id +]}) (installed_closed dupe)
      (initialized dupe)) as (γ) "([Hs Hfacts] & _ & Hroots)".
    iEval (rewrite /raised /roots !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[[Htable Hkey] Herr] Htemp]".
    have Hm : records h !! module_id = Some plain by done.
    have Hf : delete module_id (records h) !! frame = Some (record (locals dupe)) by done.
    have Ht : delete frame (delete module_id (records h)) !! marker = Some plain by done.
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Hm)
      (big_sepM_delete _ _ _ _ Hf) (big_sepM_delete _ _ _ _ Ht)) in "Hfacts".
    iDestruct "Hfacts" as "(Hm & Hf & Ht & _)".
    iMod (new_weak_store with "Hs") as (κ) "Hw".
    iMod (create_weak hooks γ κ (WeakWorld h ∅) _ observer WeakRef module_id None with "Hw")
      as "(Hw & Href & #Hlink & _ & _)".
    { done. }
    { done. }
    { by exists (ObjectRecord 0 (ClassBases []) ∅ []),[]. }
    { by exists plain. }
    { intros cb [=]. }
    { done. }
    have Heq : raised ⊎ {[+ module_id +]} ⊎ {[+ observer +]} =
               retained ⊎ {[+ module_id +]} by unfold retained; multiset_solver.
    iEval (rewrite Heq) in "Hw". iModIntro. iExists γ,κ.
    iFrame. done.
  Qed.

  (* The pending KeyError still owns the frame. Consume the C temporary
     and perform the observer's strong weak-reference read and release. *)
  Lemma release_client γ κ dupe rs :
    weak_store γ κ (saved dupe) (rs ⊎ {[+ module_id +]}) -∗
    hold γ module_id -∗ item γ module_id -∗ slots γ (locals dupe) -∗
    item γ marker -∗ observers γ κ ==∗
    protected γ κ dupe rs ∗ ⌜read (saved dupe) (Some module_id)⌝.
  Proof.
    iIntros "Hw Htemp Hm Hf Ht (Hd & Hkey & Herr & Hr & #Horigin)".
    iMod (release_one γ κ (saved dupe) rs module_id plain with "Hw Htemp Hm")
      as "H". iEval (rewrite /discharge /remainder before_clear) in "H".
    iDestruct "H" as "[Hw Hm]".
    iMod (read_kept γ κ hooks (saved dupe) rs observer WeakRef module_id
      (λ _, before_clear dupe rs) with "Hw Horigin Hr") as "(Hw & Hr & %Hcheck)".
    destruct Hcheck as [Hread _].
    iModIntro. iSplitL; last done. iFrame. done.
  Qed.

  Definition remaining γ (dupe : bool) :=
    if dupe then item γ module_id else retired γ module_id.

  Lemma release_first γ κ dupe :
    parked γ κ dupe ==∗
    weak_store γ κ (cleared dupe) retained ∗ remaining γ dupe ∗
    slots γ (marker :: tail dupe) ∗ item γ marker ∗ observers γ κ.
  Proof.
    iIntros "(Hw & Hm & Hf & Ht & Hobs)".
    iMod (clear_slot γ κ (saved dupe) retained frame (record (locals dupe))
      [] (marker :: tail dupe) module_id plain eq_refl with "Hw Hf Hm") as "H".
    iEval (fold (moved dupe)) in "H".
    iEval (rewrite /discharge /remainder first_slot) in "H".
    iDestruct "H" as "(Hw & Hf & Hm)".
    iModIntro. destruct dupe; by iFrame.
  Qed.

  Lemma run_marker γ κ dupe :
    weak_store γ κ (cleared dupe) retained -∗ slots γ (marker :: tail dupe) -∗
    item γ marker -∗ observers γ κ ==∗
    weak_store γ κ (seen dupe) retained ∗ slots γ (tail dupe) ∗
    retired γ marker ∗ observers γ κ ∗ ⌜read (during dupe) (observed dupe)⌝.
  Proof.
    iIntros "Hw Hf Ht (Hd & Hkey & Herr & Hr & #Horigin)".
    iMod (take_slot γ κ (cleared dupe) retained frame (record (marker :: tail dupe))
      [] (tail dupe) marker eq_refl with "Hw Hf") as "(Hw & Hf & Hmarker)".
    iMod (read_kept γ κ hooks (during dupe) active observer WeakRef module_id
      (during_kept dupe) with "Hw Horigin Hr") as "(Hw & Hr & %Hcheck)".
    destruct Hcheck as [Hread _]. rewrite during_read in Hread.
    iMod (release_final γ κ (during dupe) retained marker plain (marker_done dupe)
      with "Hw Hmarker Ht") as "[Hw #Hdead]".
    iModIntro. iFrame. by iFrame "#".
  Qed.

  Lemma finish_slots γ κ dupe :
    weak_store γ κ (seen dupe) retained -∗ slots γ (tail dupe) -∗ remaining γ dupe ==∗
    weak_store γ κ (finished dupe) retained ∗ slots γ [] ∗ retired γ module_id.
  Proof.
    iIntros "Hw Hf Hm". destruct dupe; last by iFrame.
    iMod (take_slot γ κ (seen true) retained frame (record [module_id]) [] [] module_id
      eq_refl with "Hw Hf") as "(Hw & Hf & Hr)".
    iMod (release_final γ κ last_alias retained module_id plain alias_done
      with "Hw Hr Hm") as "[Hw Hgone]". by iFrame.
  Qed.

  Definition history dupe :=
    read (saved dupe) (Some module_id) ∧ read (during dupe) (observed dupe) ∧
    read (finished dupe) None.

  Definition completed γ κ dupe :=
    (weak_store γ κ (finished dupe) retained ∗ slots γ [] ∗
      retired γ module_id ∗ retired γ marker ∗ observers γ κ)%I.

  Theorem clear_saved γ κ dupe :
    parked γ κ dupe ==∗ completed γ κ dupe ∗
      ⌜read (during dupe) (observed dupe) ∧ read (finished dupe) None⌝.
  Proof.
    iIntros "Hparked".
    iMod (release_first with "Hparked") as "(Hw & Hm & Hf & Ht & Hobs)".
    iMod (run_marker with "Hw Hf Ht Hobs") as "(Hw & Hf & #Hmarker & Hobs & %Hmiddle)".
    iMod (finish_slots with "Hw Hf Hm") as "(Hw & Hf & #Hgone)".
    iDestruct "Hobs" as "(Hd & Hkey & Herr & Hr & #Horigin)".
    iDestruct (read_retired hooks γ κ (finished dupe) retained observer WeakRef module_id
      with "Hw Horigin Hr Hgone") as %Hfinal.
    iModIntro. iSplitL; first by iFrame; iFrame "#".
    iPureIntro. by destruct Hfinal as [_ [Hread _]].
  Qed.

  Theorem run dupe :
    ⊢ |==> ∃ γ κ, completed γ κ dupe ∗ ⌜history dupe⌝.
  Proof.
    iMod (setup dupe) as (γ κ) "(Hw & Htemp & Hm & Hf & Ht & Hobs)".
    iMod (release_client with "Hw Htemp Hm Hf Ht Hobs") as "[Hparked %Hread]".
    iMod (clear_saved with "Hparked") as "[Hdone %Hlater]".
    iModIntro. iExists γ,κ. by iFrame.
  Qed.
End Trace.
