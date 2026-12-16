From Stdlib Require Import PeanoNat.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution.
From SnakeEyes.Palladium Require Import HeldCalls HeldSample HeldLiveness GetterHeap
  OperandProgram OperandOutcome.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge ManagerBounds OperandHistory.

Local Open Scope nat_scope.

(* Echo records one explicit increment per invocation. An exceptional
   exit never executes the suffix, but can have a nonempty log. *)
Fixpoint held_log choices w log :=
  match choices with
  | [] => log
  | b::more =>
      let updated := operand_log b w log in
      match sample_result b w with
      | Returned _ => held_log more Replaced updated
      | Raised e => updated
      end
  end.

Fixpoint held_space choices w :=
  match choices with
  | [] => 0
  | b::more => Nat.max (operand_capacity b w)
      (match sample_result b w with
       | Returned _ => held_space more Replaced
       | Raised _ => 0
       end)
  end.

Lemma held_capacity choices w : held_space choices w ≤ 1.
Proof.
  induction choices as [|b more IH] in w |- *; first exact (Nat.le_0_l _).
  cbn [held_space]. apply Nat.max_lub.
  - destruct w as [[|]|],b; cbn; lia.
  - destruct (sample_result b w); [apply IH|lia].
Qed.

Section Programs.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation m := (stack_semantics (compiled_operands ptr syms)).
  Local Notation action choices := (Held.execute (call m) 2 (samples choices)).
  Local Notation world := ((access_state * list nat) * state)%type.
  Definition after_request more saved (r : api_result nat nat)
      (v : world) out t :=
    match r with
    | Returned y => action more (y::saved) v out t
    | Raised e => out = (saved,Raised e) ∧ t = v
    end.

  Theorem held_history choices saved w log :
    history syms (action choices saved) (w,log) (held_space choices w)
      (sample_locals choices saved w).1
      ((sample_locals choices saved w).2,held_log choices w log).
  Proof.
    induction choices as [|b more IH] in saved,w,log |- *.
    - apply history_local. done.
    - cbn [sample_locals held_log held_space].
      have Hrun := operand_history ptr syms b w log.
      apply (history_compose syms (call m 10 (sample_args b)) (after_request more saved)
        _ _ _ _ _ _ _ Hrun).
      destruct (sample_result b w) as [y|e].
      + apply IH.
      + apply history_local. done.
  Qed.
End Programs.

(* The n intervening aliases each contribute a retain of 13,
   regardless of the fact that it is the same object throughout. *)
Lemma held_late_history n :
  held_log (late_failure n) (Installed false) [] = replicate (S n) 13 ++ [14].
Proof.
  have Htail k log : held_log (replicate k false ++ [true]) Replaced log =
      replicate k 13 ++ log.
  { induction k as [|k IH] in log |- *; first done.
    change (held_log (replicate k false ++ [true]) Replaced (13::log) =
      replicate (S k) 13 ++ log).
    rewrite IH. clear IH. induction k; first done. by cbn; f_equal. }
  change (held_log (replicate n false ++ [true]) Replaced [13;14] =
    replicate (S n) 13 ++ [14]).
  rewrite Htail. induction n; first done. by cbn; f_equal.
Qed.
