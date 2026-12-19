From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects LastRoot RootDrain TupleRelease.
From SnakeEyes.Iris Require Import Ownership Collection CountedGraph RootList TupleRelease.
From SnakeEyes.CPython Require Import GCReference ObjectBlank ExactRoots ExactLast ExactCountTransfer.

Section Detach.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable ptr : Id -> loc.
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).
  Local Notation dying := (exact_dying (W:=W) outside fixed γ η ptr).

  (* The tuple block is private, yet every unreleased element remains
     available to a callback. Hand off these roots in execution order. *)
  Theorem detach_tuple h w rs err x d xs :
    plain h x d xs -> fixed (class_id d) = true ->
    last_root h (with_indicator rs err) x = true ->
    dying h w rs err x ==∗
    retired γ x ∗ count_space (ptr x) ∗ list_roots γ (rev xs) ∗
      current (<[x := None]> h) w (pinned rs (rev xs)) err.
  Proof.
    iIntros (Hplain Hfixed Hlast) "(Hw & Hx & Hothers & Hzero)".
    iMod (transfer_counted γ η h w rs err x d xs Hplain Hlast with "Hw Hx")
      as "(Hw & $ & $)".
    iModIntro. iSplitL "Hzero"; first by iApply (close_count_space with "Hzero").
    iFrame "Hw". by iApply (exact_retire_tuple _ _ _ _ _ _ _ _ _ Hplain Hfixed with "Hothers").
  Qed.
End Detach.
