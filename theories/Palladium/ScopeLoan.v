From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import HandlerAssets.

(* The caller chooses what a linked operation may inspect. It
   retains the complement, independently of changes to the world.
   In particular the pop ticket stays outside both assertions. *)
Section Resources.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable extra : W -> iProp Σ.
  Local Notation scope := (handler_stack Id).
  Local Notation assets := (scope_assets γ η).

  Definition scope_split (loan : scope -> W -> iProp Σ) (kept : scope -> iProp Σ) :=
    ∀ t w, extra w ∗ assets t ⊣⊢ loan t w ∗ kept t.

  Definition visible_scope t w := (extra w ∗ assets t)%I.

  Lemma loan_scope : scope_split visible_scope (λ _, emp%I).
  Proof. intros t w. by rewrite right_id. Qed.

  Lemma retain_scope : scope_split (λ _,extra) assets.
  Proof. done. Qed.
End Resources.
