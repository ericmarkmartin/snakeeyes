From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import Increment CountWord ReferenceCounts Release ReleaseCounts.

Local Open Scope Z_scope.

Section Shared.
  Context {E : Type} `{Countable Id, !objectsG Σ Id, !refinedcG Σ}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Local Notation runtime := (release_runtime γ ptr outside rest).

  (* The caller can retain both roots during the observation. At an
     immortal count only the lower bound is needed. *)
  Lemma shared_count_loan w err x :
    root γ x -∗ root γ x -∗ runtime w err -∗
    root γ x ∗ root γ x ∗ ∃ n, ⌜1 < n⌝ ∗ low_count (ptr x) n ∗ upper_half (ptr x) ∗
      (low_count (ptr x) n -∗ upper_half (ptr x) -∗ runtime w err).
  Proof.
    iIntros "Hx Hy (%roots & Hstore & Hlo & Hhi & Hrest)".
    iDestruct (aliases_count with "Hstore Hx Hy") as %Hboth.
    iDestruct (root_live with "Hstore Hx") as %[d Hd].
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hd with "Hlo") as "[Hword Hlo]".
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hd with "Hhi") as "[Hupper Hhi]".
    iDestruct "Hword" as (n Hmatch) "Hword". iFrame "Hx Hy". iExists n.
    iSplit; first by iPureIntro; rewrite /count_matches /immortal_threshold in Hmatch; lia.
    iFrame "Hword Hupper". iIntros "Hword Hupper".
    iExists roots. iFrame "Hstore Hrest". iSplitL "Hlo Hword".
    - iApply "Hlo". iExists n. by iFrame.
    - by iApply "Hhi".
  Qed.

  Lemma release_while_pinned w err x dealloc (Q : iProp Σ) :
    root γ x -∗ root γ x -∗ runtime w err -∗
    (root γ x -∗ runtime w err -∗ Q) -∗
    can_release dealloc (ptr x) Q.
  Proof.
    iIntros "Hx Hy (%roots & Hstore & Hlo & Hhi & Hrest) Hpost".
    iApply (counted_release_cont with "Hx Hstore Hlo Hhi"). iSplit.
    - iIntros (d _ Hlast _) "Hstore _ _".
      iDestruct (root_present with "Hstore Hy") as %Hin. contradiction.
    - iIntros "Hstore Hlo Hhi". iApply ("Hpost" with "Hy").
      iExists (roots ∖ {[+ x +]}). by iFrame.
  Qed.
End Shared.
