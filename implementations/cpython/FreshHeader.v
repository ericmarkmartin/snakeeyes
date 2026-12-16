From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.CPython Require Import Identity CountWord ReleaseCounts CountedIdentity.

Local Open Scope Z_scope.

(* A newly owned header lies outside every live row. This uses the full
   upper word, including on rows with a shared immortal low count. *)
Lemma separate_fresh_header `{Countable Id, !refinedcG Σ} (ptr : Id -> loc) w p :
  upper_words ptr w -∗ upper_half p -∗ ⌜∀ x, live w x -> p.2 ≠ (ptr x).2⌝.
Proof.
  iIntros "Hrows Hnew". rewrite bi.pure_forall. iIntros (x). rewrite bi.pure_impl.
  iIntros ([o Ho]).
  iDestruct (big_sepM_lookup _ _ _ _ Ho with "Hrows") as "Hcell".
  iPoseProof (upper_occupied with "Hcell") as "Hold".
  iPoseProof (upper_occupied with "Hnew") as "Hnew".
  iDestruct (occupied_separate with "Hnew Hold") as %Hne.
  change (p.2 + 4 ≠ (ptr x).2 + 4) in Hne. iPureIntro. congruence.
Qed.
