From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Weakrefs WeakStorage
  CacheProgram CachePairScene CachePairChecks CacheTraceback TraceRelease.
From SnakeEyes.Iris Require Import Ownership WeakStorage CacheTraceback.

Local Notation read :=
  (read_weak (stored_weak hooks) AcquireTarget observer).

Section Release.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat)}.
  Local Notation hold γ := (root γ module_id).

  Definition follows γ κ dupe w :=
    protected γ κ dupe (expanded w).

  (* The release event consumes precisely the extra ledger occurrence.
     The graph has two additional roots for the error and the observer.
     It also exposes the module through an internal edge of the frame. *)
  Theorem apply_release γ κ dupe w after :
    last_release w after ->
    follows γ κ dupe w -∗ hold γ ==∗
    follows γ κ dupe after ∗
    ⌜read (saved dupe) (Returned (Some module_id)) (saved dupe)⌝.
  Proof.
    iIntros (Hdrop) "([Hs Hlinks] & Hm & Hf & Ht & Hobs) Htemp".
    iDestruct (root_present with "Hs Htemp") as %Hpresent.
    have Hr := count_release w after Hdrop Hpresent.
    iEval (rewrite Hr) in "Hs".
    iApply (release_client γ κ dupe (expanded after)
      with "[Hs Hlinks] Htemp Hm Hf Ht Hobs"). by iFrame.
  Qed.

  Lemma enter dupe :
    ⊢ |==> ∃ γ κ, follows γ κ dupe (before_release roots) ∗ hold γ.
  Proof.
    iMod (setup dupe) as (γ κ) "(Hw & Htemp & Hm & Hf & Ht & Hobs)".
    have Hcount : expanded (before_release roots) = retained ⊎ {[+ module_id +]}.
    { rewrite /expanded /before_release /retained /raised /=. multiset_solver. }
    iModIntro. iExists γ,κ. rewrite /follows Hcount. by iFrame.
  Qed.

  Lemma replay γ κ dupe after :
    last_release (before_release roots) after ->
    follows γ κ dupe (before_release roots) -∗ hold γ ==∗
    ⌜after = (final KeyError,roots)⌝ ∗
    parked γ κ dupe ∗ ⌜read (saved dupe) (Returned (Some module_id)) (saved dupe)⌝.
  Proof.
    iIntros (Hdrop) "Hw Hr".
    iMod (apply_release _ _ _ _ _ Hdrop with "Hw Hr") as "[Hw $]".
    have Hafter := proj1 (TraceRelease.final_state roots after) Hdrop.
    subst after. iModIntro. iSplit; first done. iExact "Hw".
  Qed.
End Release.
