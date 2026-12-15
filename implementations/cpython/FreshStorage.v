From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.CPython Require Import Identity Increment ReferenceCounts ConstantCounts.

Local Open Scope Z_scope.

Section Fresh.
  Context `{!refinedcG Σ}.

  Lemma count_one_occupied p :
    low_count p 1 -∗ occupied (low_word p).
  Proof.
    iIntros "(_ & _ & Hcell)".
    iDestruct "Hcell" as (v q [Hv [Hsat| ->]]) "Hcell"; first discriminate.
    have Hlen : length v = 4%nat by exact (val_to_Z_length _ _ _ Hv).
    destruct v as [|a rest]; first done.
    rewrite heap_mapsto_cons. iDestruct "Hcell" as "[Ha _]". by iExists a.
  Qed.

  Lemma count_one_exclusive p n :
    low_count p 1 -∗ low_count p n -∗ False.
  Proof.
    iIntros "Hnew Hold".
    iDestruct (low_count_agree with "Hnew Hold") as %<-.
    iPoseProof (count_one_occupied with "Hnew") as "Hnew".
    iPoseProof (count_one_occupied with "Hold") as "Hold".
    by iDestruct (occupied_separate with "Hnew Hold") as %Hne.
  Qed.

  (* A table without retired identities uses the Caesium locations
     directly as object identities. A fresh count cannot alias any
     live row, even when the old object is immortal. *)
  Lemma fresh_address (h : Objects.object_heap loc) roots outside p :
    (∀ x, h !! x ≠ Some None) ->
    physical_counts (λ x, x) outside h roots -∗ low_count p 1 -∗ ⌜h !! p = None⌝.
  Proof.
    iIntros (Hlive) "Hcounts Hnew".
    destruct (h !! p) as [[row|]|] eqn:Hrow; [|by exfalso; apply (Hlive p)|done].
    iDestruct (big_sepM_lookup _ _ _ _ Hrow with "Hcounts") as "Hcell".
    iDestruct "Hcell" as (n _) "Hold". by iDestruct (count_one_exclusive with "Hnew Hold") as "[]".
  Qed.
End Fresh.
