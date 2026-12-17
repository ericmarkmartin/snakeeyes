From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Interop.
From SnakeEyes.Palladium Require Import GetterHeap GetterModel GetterProgram GetterOutcome
  DoubleRead DoubleReadRuns.

Import Reads.

Lemma read_slot_at first w :
  effect_at (calls first 3 [2;6]) w (read_outcome false w) Replaced.
Proof.
  intros r t. rewrite read_service /fields access_read.
  destruct w as [[|]|]; [apply getter_run|apply getter_run|done].
Qed.

(* The picker receives the original descriptor and the instance
   attribute in that order. A failing descriptor prevents the
   second read and picker invocation. *)
Theorem chosen_read first w :
  effect_at (calls first 24 [22;3;2]) w (read_outcome (negb first) w) Replaced.
Proof.
  intros r t. rewrite two_requests /read_pair.
  destruct w as [[|]|].
  - exact (chain_error_at _ _ 7 _ _ (read_slot_at first (Installed true)) r t).
  - rewrite (chain_at _ _ 14 _ _ (read_slot_at first (Installed false)))
      (chain_at _ _ 13 _ _ (read_slot_at first Replaced)). destruct first; apply pick_run.
  - rewrite !(chain_at _ _ 13 _ _ (read_slot_at first Replaced)). destruct first; apply pick_run.
Qed.

(* A parameter name is not evidence of the selected implementation.
   When both parameters name the picker, the class remains untouched. *)
Theorem alias_reader first w :
  effect_at (calls first 24 [22;22;2]) w (Returned (if first then 2 else 6)) w.
Proof.
  intros r t. rewrite two_requests /read_pair
    !(chain_at _ _ _ _ _ (pick_run first 2 6 w)).
  destruct first; apply pick_run.
Qed.

Example alias_retains_class :
  calls true 24 [22;22;2] (Installed true) (Returned 2) (Installed true) ∧
  ¬ calls true 24 [22;3;2] (Installed true) (Returned 2) (Installed true).
Proof. rewrite alias_reader chosen_read. naive_solver. Qed.
