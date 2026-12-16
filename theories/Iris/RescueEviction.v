From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Weakrefs WeakStorage WeakHandoff
  CacheScene ImportScene ByteLifetime ImportRescue RescueGraph RescueEviction.
From SnakeEyes.Iris Require Import Ownership WeakStorage WeakFrame CountedTransition
  RegisteredResult ResultObserver ByteLifetime ImportRescue.

Section Evict.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat),
    !ghost_varG Σ (ImportScene.state * option nat)}.
  Local Notation record γ := (object_fact γ primary 1 data).
  Local Notation target_fact γ := (object_fact γ transient 1 data).
  Local Notation view := (read_weak (stored_weak watch) AcquireTarget observer).
  Local Notation result := (observed watch pool observer transient listener).

  Lemma remove_pair γ κ :
    weak_store γ κ linked stable -∗ object_fact γ primary 1 pair_data ==∗
    weak_store γ κ watched (stable ⊎ {[+ transient +]} ⊎ {[+ name +]}) ∗
    record γ ∗ root γ transient ∗ root γ name.
  Proof.
    iIntros "Hs Htable".
    iMod (take_slot γ κ linked stable primary pair_data [name] [] transient
      eq_refl with "Hs Htable") as "(Hs & Htable & $)".
    iEval (rewrite pair_prior) in "Hs".
    iMod (take_slot γ κ key_only _ primary key_data [] [] name eq_refl
      with "Hs Htable") as "(Hs & $ & $)".
    by iEval (rewrite key_prior) in "Hs".
  Qed.

  (* Close the second C result and check that a lock still succeeds.
     Eviction then transfers both table edges into temporary roots.
     No user code runs before publication of the empty mapping. *)
  Lemma evict γ η κ :
    returned_again γ η κ ==∗
    root γ primary ∗ record γ ∗ target_fact γ ∗ result γ η κ table key_released ∗
    ⌜view linked (Returned (Some transient)) linked⌝.
  Proof.
    iIntros "H".
    iMod (close_again with "H")
      as "(($ & Hr & Htable & $ & Hd & #Ho & Hlinks & %Ht) & Hs & Hv & _)".
    iMod (read_kept γ κ watch linked stable observer WeakRef transient (λ _,retained)
      with "[Hs Hlinks] Ho Hr") as "(Hs & Hr & %Hread)"; first by iFrame.
    rewrite probe in Hread.
    iMod (remove_pair with "Hs Htable") as "([Hs Hlinks] & $ & Hobj & Hkey)".
    iMod (ghost_var_update (removed,(None : option nat)) with "Hv") as "Hv".
    iMod (release_root ops γ (weak_heap watched) η (stable ⊎ {[+ transient +]})
      (Returned name) removed with "[Hkey Hs Hv]") as "H"; first by iFrame.
    iModIntro. iSplit; last by iPureIntro; exact (proj1 Hread).
    iFrame "Ho Hr Hd Hlinks Hobj". iSplit; first done. iExact "H".
  Qed.

  (* No further finalizer runs on the second loss of the last strong
     reference. Weak notification is delayed until this point. *)
  Theorem retire_rescued γ η κ :
    returned_again γ η κ ==∗
    root γ primary ∗ record γ ∗ retired γ transient ∗ retired γ observer ∗
    counted γ (weak_heap (expire cleared observer)) η value_released table None ∗
    ⌜view linked (Returned (Some transient)) linked ∧ final_receipt⌝.
  Proof.
    iIntros "H". iMod (evict with "H") as "($ & $ & Ht & H & %Hseen)".
    iMod (release_observed watch pool observer transient listener γ η ops κ table
      key_released data eq_refl none_live evicted with "Ht H") as "H".
    iAssert (⌜final_receipt⌝)%I as %Hreceipt.
    { iDestruct "H" as "[%Hchecks _]".
      destruct Hchecks as [Htest [(_ & _ & Ha & _) Hrun]].
      iPureIntro. exact (conj Htest (conj Ha Hrun)). }
    iMod (release_observer watch pool observer transient listener γ η κ
      table value_released last_reference with "H") as "($ & $ & _ & _ & $)".
    by iPureIntro.
  Qed.
End Evict.
