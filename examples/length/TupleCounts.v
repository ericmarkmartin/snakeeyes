From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership RootList.
From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Increment ReferenceCounts.

(* Two aliases of an owned result contribute two logical roots. In
   the pinned build the low word can saturate in the immortal range.
   Permit inspection of the count while retaining a restoration wand. *)
Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option Id -> iProp Σ.
  Local Notation runtime := (counted_runtime γ ptr outside rest).

  Definition alias_count h y :=
    Z.min immortal_threshold (2 + Z.of_nat (external_count outside h y)).

  Lemma inspect_alias_count h err y :
    root γ y -∗ root γ y -∗ runtime h err -∗
      root γ y ∗ root γ y ∗
      ∃ n, ⌜alias_count h y ≤ n⌝ ∗ low_count (ptr y) n ∗
        (low_count (ptr y) n -∗ runtime h err).
  Proof.
    iIntros "Hfirst Hsecond Hw".
    iDestruct "Hw" as (rs) "(Hs & Hcounts & Hrest)".
    iDestruct (root_live with "Hs Hfirst") as %(d & Hd).
    iAssert ⌜list_to_set_disj [y;y] ⊆ rs⌝%I as %Hsub.
    { iApply (list_roots_included with "Hs"). by rewrite /list_roots !big_sepL_cons; iFrame. }
    iFrame "Hfirst Hsecond".
    have Htwo : (2 ≤ multiplicity y rs)%nat.
    { specialize (Hsub y). by rewrite !list_to_set_disj_cons list_to_set_disj_nil
        !multiplicity_disj_union !multiplicity_singleton_eq multiplicity_empty in Hsub. }
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hd with "Hcounts") as "[Hcell Hclose]".
    iDestruct "Hcell" as (n Hmatch) "Hn". iExists n. iFrame "Hn".
    iSplit.
    - iPureIntro. rewrite /alias_count. destruct Hmatch as [_ [->|[Himm _]]]; lia.
    - iIntros "Hn". iExists rs. iFrame "Hs Hrest". iApply "Hclose". iExists n. by iFrame.
  Qed.
End Counts.
