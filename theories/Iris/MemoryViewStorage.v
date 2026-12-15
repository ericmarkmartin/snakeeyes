From iris.base_logic.lib Require Import ghost_map invariants.
From iris.proofmode Require Import proofmode.

(* One logical group per managed buffer. The None entry is the right
   to recover the backing storage, and each Some key is a live view.
   Closing a parent does not invalidate its independently registered
   children. The backing can also be an object-backed export ticket. *)
Definition viewGroupsΣ (Id : Type) `{Countable Id} : gFunctors :=
  #[ghost_mapΣ (option Id) unit].

Section Groups.
  Context `{Countable Id, !ghost_mapG Σ (option Id) unit, !invGS Σ}.
  Variable N : namespace.
  Implicit Types (γ : gname) (x y : Id) (s : gmap (option Id) unit) (P : iProp Σ).

  (* The manager retains half the authoritative map. The other half
     protects the backing and is present even after retirement. The
     empty map can only be installed by collecting every outstanding
     view and the receipt. *)
  Definition protected γ P : iProp Σ :=
    inv N (∃ s : gmap (option Id) unit,
      ghost_map_auth γ (1/2) s ∗ (⌜s = ∅⌝ ∨ P)).
  Definition group_state γ s P := (ghost_map_auth γ (1/2) s ∗ protected γ P)%I.
  Definition receipt γ : iProp Σ := ((None : option Id) ↪[γ] tt)%I.
  Definition member γ x : iProp Σ := (Some x ↪[γ] tt)%I.
  Definition idle : gmap (option Id) unit := {[None := tt]}.
  Definition singleton_group x := <[Some x := tt]> idle.

  Lemma begin_group x P :
    P ={⊤}=∗ ∃ γ, group_state γ (singleton_group x) P ∗ receipt γ ∗ member γ x.
  Proof.
    iIntros "HP". iMod (ghost_map_alloc_empty (K:=option Id) (V:=unit)) as (γ) "Hs".
    iMod (ghost_map_insert None tt with "Hs") as "[Hs Hr]"; first done.
    iMod (ghost_map_insert (Some x) tt with "Hs") as "[Hs Hx]"; first by simplify_map_eq.
    iDestruct "Hs" as "[Hs Hinv]".
    iMod (inv_alloc N _ (∃ s : gmap (option Id) unit,
      ghost_map_auth γ (1/2) s ∗ (⌜s = ∅⌝ ∨ P))%I with "[Hinv HP]") as "#HI".
    { iNext. iExists (singleton_group x). iFrame. }
    iModIntro. iExists γ. iFrame. done.
  Qed.

  Lemma open_group γ s (key : option Id) P :
    group_state γ s P -∗ key ↪[γ] tt ={⊤,⊤ ∖ ↑N}=∗
    ghost_map_auth γ 1 s ∗ key ↪[γ] tt ∗ ▷ P ∗
    (∀ t : gmap (option Id) unit, ghost_map_auth γ 1 t -∗
       (⌜t = ∅⌝ ∨ ▷ P) ={⊤ ∖ ↑N,⊤}=∗ group_state γ t P).
  Proof.
    iIntros "[Hs #HI] Hkey". iDestruct (ghost_map_lookup with "Hs Hkey") as %Hpresent.
    rewrite /protected. iInv "HI" as (t) "[>Ht HP]" "Hclose".
    iDestruct (ghost_map_auth_agree with "Hs Ht") as %<-.
    iCombine "Hs Ht" as "Hs".
    iDestruct "HP" as "[>%He|HP]"; first by subst; simplify_map_eq.
    iModIntro. iFrame. iIntros (t) "[Hs Ht] HP".
    iMod ("Hclose" with "[Ht HP]") as "_".
    { iNext. iExists t. iFrame. }
    iModIntro. by iFrame.
  Qed.

  Lemma another_view γ s x y P :
    s !! Some y = None ->
    group_state γ s P -∗ member γ x ={⊤}=∗
    group_state γ (<[Some y := tt]> s) P ∗ member γ x ∗ member γ y.
  Proof.
    iIntros (Hfresh) "Hs Hx".
    iMod (open_group γ s (Some x) P with "Hs Hx") as "(Hs & Hx & HP & Hclose)".
    iMod (ghost_map_insert (Some y) tt with "Hs") as "[Hs Hy]"; first done.
    iFrame "Hx Hy". iApply ("Hclose" with "Hs"). by iRight.
  Qed.

  Lemma detach_view γ s x P :
    group_state γ s P -∗ member γ x ={⊤}=∗ group_state γ (delete (Some x) s) P.
  Proof.
    iIntros "Hs Hx".
    iMod (open_group γ s (Some x) P with "Hs Hx") as "(Hs & Hx & HP & Hclose)".
    iMod (ghost_map_delete with "Hs Hx") as "Hs".
    iApply ("Hclose" with "Hs"). by iRight.
  Qed.

  Lemma member_excludes_idle γ s x P :
    group_state γ s P -∗ member γ x -∗ ⌜s ≠ idle⌝.
  Proof.
    iIntros "[Hs _] Hx". iDestruct (ghost_map_lookup with "Hs Hx") as %Hpresent.
    iPureIntro. intros ->. by rewrite /idle lookup_singleton_ne in Hpresent.
  Qed.

  Lemma one_receipt γ : receipt γ -∗ receipt γ -∗ False.
  Proof. iIntros "Ha Hb". iDestruct (ghost_map_elem_ne with "Ha Hb") as %Hneq. done. Qed.

  Lemma reclaim γ P : group_state γ idle P -∗ receipt γ ={⊤}=∗ ▷ P.
  Proof.
    iIntros "Hs Hr".
    iMod (open_group γ idle None P with "Hs Hr") as "(Hs & Hr & HP & Hclose)".
    iMod (ghost_map_delete with "Hs Hr") as "Hs".
    iMod ("Hclose" with "Hs []") as "_"; last done.
    iLeft. iPureIntro. by rewrite /idle delete_singleton.
  Qed.

  Lemma parent_then_child x y P :
    x ≠ y -> P ={⊤}=∗ ∃ γ s, group_state γ s P ∗ receipt γ ∗ member γ y ∗
      ⌜s ≠ idle⌝ ∗ ⌜delete (Some y) s = idle⌝.
  Proof.
    iIntros (Hne) "HP".
    iMod (begin_group x with "HP") as (γ) "(Hs & Hr & Hx)".
    iMod (another_view _ _ _ y with "Hs Hx") as "(Hs & Hx & Hy)".
    { rewrite /singleton_group /idle lookup_insert_ne; last congruence.
      by rewrite lookup_singleton_ne. }
    iMod (detach_view with "Hs Hx") as "Hs".
    iDestruct (member_excludes_idle with "Hs Hy") as %Hlive.
    iModIntro. iExists γ,(delete (Some x) (<[Some y := tt]> (singleton_group x))). iFrame. iSplit; first done.
    iPureIntro. rewrite /singleton_group delete_insert_ne; last congruence.
    rewrite (delete_insert_id idle (Some x) tt); last by rewrite /idle lookup_singleton_ne.
    apply delete_insert_id. by rewrite /idle lookup_singleton_ne.
  Qed.

  Lemma child_releases_last x y P :
    x ≠ y -> P ={⊤}=∗ ∃ γ s,
      group_state γ s P ∗ receipt γ ∗ member γ y ∗
      ⌜s ≠ idle⌝ ∗
      (group_state γ s P -∗ receipt γ -∗ member γ y ={⊤}=∗ ▷ P).
  Proof.
    iIntros (Hne) "HP".
    iMod (parent_then_child x y P Hne with "HP") as (γ s) "(Hs & Hr & Hy & %Hlive & %Hlast)".
    iModIntro. iExists γ,s. iFrame. iSplit; first done.
    iIntros "Hs Hr Hy". iMod (detach_view with "Hs Hy") as "Hs".
    rewrite Hlast. iApply (reclaim with "Hs Hr").
  Qed.
End Groups.
