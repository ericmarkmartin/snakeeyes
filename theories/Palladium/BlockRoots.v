From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Expression ExpressionOwnership.

Section Roots.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable table : pools Id.
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation locals := (input_roots table).

  Lemma exchange_roots xs ys zs w err :
    frame (xs ++ ys ++ zs) w err ⊣⊢ frame (ys ++ xs ++ zs) w err.
  Proof.
    rewrite /protected_frame !list_to_set_disj_app !list_roots_app.
    rewrite (assoc_L _ (list_to_set_disj xs)) (comm_L _ (list_to_set_disj xs))
      -(assoc_L _ (list_to_set_disj ys)).
    by rewrite (assoc _ (list_roots γ xs)) (comm _ (list_roots γ xs))
      -(assoc _ (list_roots γ ys)).
  Qed.

  (* Move the existing result root into a local slot. The runtime
     ledger and the set of outside roots stay exactly as they were. *)
  Lemma store_local v inputs w err :
    frame (value_roots v ++ locals inputs) w err ⊣⊢
    frame (locals (v :: inputs)) w err.
  Proof. apply exchange_roots. Qed.

  (* Keep the block's return value or pending exception, even when
     it aliases the local going out of scope. *)
  Lemma release_local v inputs keep w err :
    frame (keep ++ locals (v :: inputs)) w err ==∗ frame (keep ++ locals inputs) w err.
  Proof.
    cbn [input_roots stack_roots]. rewrite !(app_assoc keep).
    apply release_temporaries.
  Qed.
End Roots.
