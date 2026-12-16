From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheProfile ImportCache.
From SnakeEyes.Iris Require Import Contract Loan Ownership OperatorPhase RegisteredReply
  RegisteredStorage CacheTable Realization CountedTransition.

Section Table.
  Context {S : Type} `{Countable Id}.
  Variable p : CacheProgram.program S Id.
  Variable pool : object_heap Id.
  Definition supported := (∀ s, live pool (mapping p s)) ∧
    (∀ direct,ready pool id (query p direct)).

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (registered γ pool η).
  Local Notation hold := (root γ).
  Local Notation dec := (drop p γ pool η).
  Local Notation direct := (lookup p γ pool η).

  (* import_get_module keeps the current mapping independently of the
     name. Its fresh read does no initialization check or second probe. *)
  Definition entry := read_table (profile p) (opened p γ pool η) (capture p γ pool η)
    (direct true) (direct false) dec.

  Theorem implement :
    supported -> ⊢ loan_operation current hold (accepted_ref hold) (find (profile p)) entry.
  Proof.
    intros [Hmap Hquery].
    iApply (implement_find_open (profile p) (opened p γ pool η) hold
      (capture p γ pool η) (direct true) (direct false) dec current).
    - iApply (capture_ok p γ pool η Hmap).
    - iApply (route_ok p γ pool η true (Hquery true)).
    - iApply (route_ok p γ pool η false (Hquery false)).
    - iApply (drop_ok p γ pool η).
  Qed.

  Lemma realize : realizable entry.
  Proof.
    apply realize_table; [apply realize_counted|apply realize_answer|
      apply realize_answer|apply realize_counted].
  Qed.
End Table.
