From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ParseUnits.
From SnakeEyes.Iris Require Import Contract ParseUnits Realization.

(* Realize the positional interpreter directly. The services can be
   nondeterministic. A failed visit realizes exactly the registered
   rollback calls, including any nested work performed by a converter. *)
Section Interpreter.
  Context {Σ : gFunctors} {H D Y E : Type}.
  Variable visit : binding Σ (D * H) (unit_result Y E).
  Variable undo : binding Σ D unit.

  Lemma realize_walk ds hs (K : list (progress Y) -> api_result unit E -> iProp Σ) :
    realizable visit -> walk visit ds hs K ==∗ ∃ steps out, K steps out.
  Proof.
    intros Hv. revert hs K. induction ds as [|d ds IH]; intros [|h hs] K;
      simpl; iIntros "H".
    - by iExists [], (Returned tt).
    - by iDestruct "H" as "[]".
    - by iExists (repeat Skipped (S (length ds))), (Returned tt).
    - iMod (Hv (d,h) _ with "H") as ([[y b]|[written e]]) "H".
      + iMod (IH hs _ with "H") as (steps out) "H".
        by iExists (Wrote y b :: steps),out.
      + by iExists (FailedAt written :: repeat Skipped (length ds)),(Raised e).
  Qed.

  Lemma realize_rollback ds (steps : list (progress Y)) (Q : iProp Σ) :
    realizable undo -> rollback undo ds steps Q ==∗ Q.
  Proof.
    intros Hu. revert steps. induction ds as [|d ds IH]; intros [|step rest];
      simpl; iIntros "H"; try done.
    destruct step as [|written|y []]; try by iApply IH.
    iMod (Hu d _ with "H") as (_) "H". by iApply IH.
  Qed.

  Theorem realize_conversions :
    realizable visit -> realizable undo -> realizable (convert_binding visit undo).
  Proof.
    iIntros (Hv Hu [ds hs] Φ) "H".
    iMod (realize_walk ds hs _ Hv with "H") as (steps [u|e]) "H".
    - by iExists (finished steps (Returned u)).
    - iExists (finished steps (Raised e)). by iApply (realize_rollback ds steps).
  Qed.

  Theorem realize_tuple {F} (start : binding Σ (H * F * list D) (api_result (list H) E)) :
    realizable visit -> realizable undo -> realizable start ->
    realizable (tuple_binding visit undo start).
  Proof.
    iIntros (Hv Hu Hs arg Φ) "H". iMod (Hs arg _ with "H") as ([hs|e]) "H".
    - by iApply (realize_conversions Hv Hu (arg.2,hs)).
    - by iExists (before_first (length arg.2) e).
  Qed.
End Interpreter.
