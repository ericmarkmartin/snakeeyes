From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership Collection Tracing.
From SnakeEyes.Palladium Require Import Expression ExpressionOwnership ExpressionBoundary.

(* A callback sees its own frame, plus the private record facts.
   There may be arbitrary other roots, including suspended callers'
   temporaries. A heap rewrite must work with all of them in place. *)
Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Definition frame_facts w err := (group_facts γ (records (heap w)) ∗ extra w err)%I.
  Local Notation policy := (private_roots frame_facts).

  Lemma support_graph_operation held w action out after :
    effect_at action w out after ->
    Forall (live (heap after)) (result_roots out) ->
    (∀ rs, tracing_state γ (heap w) rs -∗ extra w None ==∗
      tracing_state γ (heap after) rs ∗ extra after (pending out)) -∗
    supports_expression γ heap policy held w action.
  Proof.
    iIntros (Haction Hlive) "Hchange".
    iApply (supports_exact _ _ _ _ _ _ _ _ Haction).
    iIntros "[H Hrefs]". iDestruct "H" as (outside) "[Hs [Hfacts He]]".
    iMod ("Hchange" with "[Hs Hfacts] He") as "([Hs Hfacts] & He)"; first by iFrame.
    iApply (acquire_temporaries _ _ _ _ _ _ _ Hlive).
    iFrame "Hrefs". iExists outside. by iFrame.
  Qed.
End Graph.
