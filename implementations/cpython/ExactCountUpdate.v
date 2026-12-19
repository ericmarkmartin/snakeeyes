From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.CPython Require Import Increment Immortal Retain ReferenceCounts SharedCount
  Release ExactCounts.

Local Open Scope Z_scope.

Section Update.
  Context `{Countable Id}.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (x : Id).
  Local Notation value := (exact_value outside fixed).
  Local Notation held rs x := (register rs (Some x)).

  Definition retainable h rs x :=
    fixed x = true ∨ 0 < value h rs x < max_int u32.
  Definition shared_after h rs x :=
    fixed x = true ∨ 0 < value h rs x ∧ value h rs x + 1 < immortal_threshold.

  Lemma exact_increment h rs x :
    retainable h rs x -> 0 < value h rs x ∧
      incremented (value h rs x) = value h (held rs x) x.
  Proof.
    intros Hroom. destruct (fixed x) eqn:Hx.
    - rewrite /exact_value Hx. split; first done. by apply (proj2 (saturation_sticky 0)).
    - destruct Hroom as [Hbad|[Hmin Hmax]]; first congruence.
      split; first done. rewrite /register (exact_extra _ _ _ _ _ Hx) /incremented. lia.
  Qed.

  Lemma exact_decrement h rs x :
    shared_after h rs x -> 1 < value h (held rs x) x ∧
      shared_step (value h (held rs x) x) = value h rs x.
  Proof.
    intros Hroom. destruct (fixed x) eqn:Hx.
    - by rewrite /exact_value Hx.
    - destruct Hroom as [Hbad|[Hmin Hmax]]; first congruence.
      rewrite /register (exact_extra _ _ _ _ _ Hx) /shared_step /immortal
        bool_decide_false; lia.
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Local Notation counts := (exact_counts outside fixed ptr).

  Theorem exact_retain h rs x :
    live h x -> retainable h rs x ->
    counts h rs -∗ can_retain (ptr x) (counts h (held rs x)).
  Proof.
    intros [d Hx] Hroom. destruct (exact_increment _ _ _ Hroom) as [Hn Hinc].
    rewrite (exact_split _ _ _ _ _ _ _ Hx).
    iIntros "[[Hlo Hhi] Hrest]". iExists (value h rs x). iFrame "Hlo".
    iSplit; first done. iIntros "Hlo". iModIntro.
    rewrite (exact_split _ _ _ _ _ _ _ Hx) /register exact_others_pin -Hinc. by iFrame.
  Qed.

  Theorem exact_shared h rs x dealloc :
    live h x -> shared_after h rs x ->
    counts h (held rs x) -∗ can_release dealloc (ptr x) (counts h rs).
  Proof.
    intros [d Hx] Hshared. destruct (exact_decrement _ _ _ Hshared) as [Hn Hdec].
    rewrite (exact_split _ _ _ _ _ _ _ Hx) /register exact_others_pin.
    iIntros "[Hx Hrest]".
    iApply (can_release_mono with "[Hx]").
    - by iApply (can_release_shared _ _ _ Hn with "Hx").
    - iIntros "Hx". rewrite (exact_split _ _ _ _ _ _ _ Hx) -Hdec. by iFrame.
  Qed.
End Update.
