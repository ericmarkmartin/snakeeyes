From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Finalizers DirectFinalization.
From SnakeEyes.Iris Require Import Ownership Tracing Finalizers.

Section Direct.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Implicit Types (γ : object_names) (κ : gname) (w : finalizer_world Id) (x : Id).

  Theorem begin_direct γ κ w x :
    eligible w x ->
    finalizer_store γ κ w ==∗
      finalizer_store γ κ (enter w x) ∗ root γ x ∗
      ⌜bit (enter w x) x = false ∧ ¬eligible (enter w x) x⌝.
  Proof.
    iIntros (Hentry) "([Hs Hfacts] & Hflags & %Hlive)".
    iMod (root_acquire γ _ _ x (Hlive _ (proj1 Hentry)) with "Hs") as "[Hs Hx]".
    iModIntro. iFrame "Hx". iSplit.
    - rewrite /finalizer_store /tracing_state /enter /=. iFrame. done.
    - iPureIntro. split; [apply before|apply active_once]; by apply entered.
  Qed.

  (* The root being handed back is still live in the post-callback
     graph. Update the existing registry without changing that graph
     or its counts. The two internal registry updates are composed
     within one basic update with no intervening program execution. *)
  Theorem stamp_direct γ κ w x :
    armed w x -> finalizer_store γ κ w -∗ root γ x ==∗
      finalizer_store γ κ (stamp w x) ∗ root γ x ∗ finalized κ x ∗
      ⌜bit (stamp w x) x = true ∧ ¬armed (stamp w x) x⌝.
  Proof.
    iIntros (Harmed) "Hs Hx".
    iDestruct (world_valid with "Hs") as %(_ & _ & Hlive).
    iMod (begin_callback γ κ w x Harmed with "Hs") as "(Hs & Hdone & Htmp)".
    iMod (end_callback γ κ (start w x) x with "Hs Htmp") as "Hs".
    rewrite net. iModIntro. iFrame. iPureIntro.
    split; [by apply after, Hlive|apply once].
  Qed.
End Direct.
