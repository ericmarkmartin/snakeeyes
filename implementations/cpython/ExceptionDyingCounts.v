From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts SharedCount
  ExceptionContextCounts ExceptionSharedClear.

Local Open Scope Z_scope.

Section Edges.
  Context `{Countable Id}.
  Variable site : context_site Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation graph := (ContextEdge.heap site).
  Local Notation refs old y := (external_count (λ _, outside) (graph old) y).

  Lemma context_extra x :
    refs (Some x) x = S (refs None x).
  Proof.
    rewrite /external_count (context_incoming site (Some x)) /register
      multiplicity_disj_union multiplicity_singleton_eq. lia.
  Qed.

  Lemma context_other x y :
    y ≠ x -> refs (Some x) y = refs None y.
  Proof.
    intros Hne. rewrite /external_count (context_incoming site (Some x)) /register
      multiplicity_disj_union multiplicity_singleton_ne; [lia|congruence].
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Local Notation cell := (count_cell ptr (λ _, outside)).
  Local Notation others old rs :=
    (other_counts ptr (λ _, outside) (graph old) rs src).

  (* Keep the owner's zero or temporary count separate throughout.
     The context contributes one incoming edge to x and a suspended
     indicator contributes at least one root, even without any other
     references to x. No count depends on the order of the other edges. *)
  Lemma lend_dying_context x (rs : gmultiset Id) :
    x ≠ src -> live (graph (Some x)) x -> x ∈ rs ->
    others (Some x) rs -∗ ∃ n, ⌜1 < n⌝ ∗ count_words (ptr x) n ∗
      (count_words (ptr x) (cleared_word n) -∗ others None rs).
  Proof.
    intros Hne [d Hd] Hx.
    have Hidx : delete src (graph (Some x)) = delete src (graph None)
      by rewrite /ContextEdge.heap /object_heap !delete_insert_eq.
    set idx := delete src (graph None).
    have Hlookup : idx !! x = Some (Some d) by rewrite /idx -Hidx lookup_delete_ne; [done|congruence].
    rewrite /other_counts Hidx. fold idx.
    rewrite (big_sepM_delete (cell (graph (Some x)) rs) idx x (Some d) Hlookup).
    iIntros "[[Hlo Hrest] Hupper]".
    iEval (rewrite (big_sepM_delete (upper_cell ptr) idx x (Some d) Hlookup)) in "Hupper".
    iDestruct "Hupper" as "[Hhi Hupper]".
    iDestruct "Hlo" as (n Hn) "Hlo".
    rewrite context_extra Nat.add_succ_l in Hn.
    have Hshared : 1 < n.
    { rewrite elem_of_multiplicity in Hx.
      destruct Hn as [_ [Hn|[Hn _]]]; last by rewrite /immortal_threshold in Hn; lia.
      lia. }
    iExists n. iSplit; first done. iFrame "Hlo Hhi".
    iIntros "[Hlo Hhi]".
    rewrite (big_sepM_delete (upper_cell ptr) idx x (Some d) Hlookup)
      (big_sepM_delete (cell (graph None) rs) idx x (Some d) Hlookup).
    iFrame "Hhi Hupper".
    iSplitL "Hlo"; first by iExists _; iFrame; iPureIntro; apply cleared_matches.
    iApply (big_sepM_mono with "Hrest"). intros y entry Hy.
    apply lookup_delete_Some in Hy as [Hne' _].
    by rewrite /count_cell (context_other x y).
  Qed.
End Edges.
