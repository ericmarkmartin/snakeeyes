From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Argument Effects.

(* Expose only the selected binding. Rewriting this equation prevents
   proof checking from unfolding the bodies of unrelated callbacks. *)
Lemma dependent_effect {Σ W A B E} (runtime : W -> option E -> iProp Σ)
    (entries : A -> binding Σ A (api_result B E)) x action w Q :
  run_effect runtime (dependent_binding entries) x action w Q =
  run_effect runtime (entries x) x action w Q.
Proof. reflexivity. Qed.

Lemma reindexed_effect {Σ W A B C E} (runtime : W -> option E -> iProp Σ)
    (entry : binding Σ A (api_result B E)) (arg : C -> A) x action w Q :
  run_effect runtime (reindex_binding entry arg) x action w Q =
  run_effect runtime entry (arg x) action w Q.
Proof. reflexivity. Qed.
