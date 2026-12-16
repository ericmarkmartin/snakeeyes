From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Resources.

(* A pure index on a local lets a contract describe an exact world
   transition. All mutable permissions stay in the runtime. *)
Section Snapshots.
  Context {Σ : gFunctors} {W Id : Type}.
  Definition known_world (x : Id) (w : W) : environment Σ W Id :=
    [(x,λ actual _, ⌜actual = w⌝%I)].

  Definition world_result {A} (w : W) (r : api_result A Id) (after : W)
      (out : api_result A Id) : iProp Σ := ⌜after = w ∧ out = r⌝%I.

  Lemma known_world_evidence (x : Id) (w actual : W) :
    evidence (Σ := Σ) (known_world x w) actual ⊣⊢ ⌜actual = w⌝.
  Proof. by rewrite /known_world /evidence big_sepL_singleton. Qed.
End Snapshots.
