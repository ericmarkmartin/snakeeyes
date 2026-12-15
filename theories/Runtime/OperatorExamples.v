From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorPhase OperatorSlots
  OperatorExecution SequenceCopies.

(* The list operand itself records each attempted power handler.
   Operand 0 belongs to the base class. Operands 1 and 2 belong to
   the subclass. Handler 2 accepts on the third attempt. *)
Definition power_trace (args : nat * nat * nat) s : execution (list nat) (option nat) unit :=
  λ seen, (Returned (if Nat.eqb s 2 && Nat.eqb (length seen) 2 then Some args.1.1 else None),
           seen ++ [s]).
Definition trace_reject (_ : nat * nat * nat) : execution (list nat) nat unit :=
  λ seen, (Raised tt, seen).

Definition trace_slots : power_slots (list nat) nat nat unit := {|
  power_types := {| same_operand_type := λ _ x y, Bool.eqb (Nat.eqb x 0) (Nat.eqb y 0);
                    derived_operand := λ _ x y, Nat.eqb x 0 && negb (Nat.eqb y 0) |};
  power_handler := λ _ x, Some (if Nat.eqb x 0 then 1 else 2);
  inplace_power_handler := λ _ _, None;
  call_power := λ x y z s seen out after, (out, after) = power_trace (x,y,z) s seen;
  power_error := λ _ _ _ w _ after, after = w
|}.

Definition trace_model := slot_power trace_slots.

Lemma trace_computes how :
  computes (execute_power trace_model how power_trace trace_reject (0,1,2))
    (power_call trace_model how 0 1 2).
Proof.
  apply execute_power_exact; first by intros s seen out after.
  intros w out after. split.
  - by intros ([] & -> & ->).
  - intros [= -> ->]. by exists tt.
Qed.

Lemma three_power_attempts how out after :
  power_call trace_model how 0 1 2 [] out after <->
  out = Returned 0 /\ after = [2;1;2].
Proof.
  rewrite (trace_computes how).
  destruct how;
    change ((out, after) = (Returned 0, [2;1;2]) <-> out = Returned 0 /\ after = [2;1;2]).
  all: split; [by intros [= -> ->]|by intros [-> ->]].
Qed.

(* Operand 0 has __index__ and a sequence table with no repeat
   operation. Operand 1 is a list. Count conversion appends 2 to the
   input list before returning a count or raising. Object 2 denotes the
   fresh result list, whose integer contents are recorded separately. *)
Inductive counter_mode := Twice | NegativeOne | FailedIndex.
Inductive counter_error := IndexFailure | UnsupportedProduct.
Record counter_world := CounterWorld {
  counter_behavior : counter_mode;
  target_items : list nat;
  product_items : option (list nat)
}.

Definition initial_counter mode := CounterWorld mode [1] None.
Definition after_index w := CounterWorld (counter_behavior w) (target_items w ++ [2]) None.
Definition after_repeat n w :=
  CounterWorld (counter_behavior w) (target_items w) (Some (repeat_items n (target_items w))).
Definition index_answer mode : api_result Z counter_error :=
  match mode with
  | Twice => Returned 2%Z
  | NegativeOne => Returned (-1)%Z
  | FailedIndex => Raised IndexFailure
  end.

Definition counter_slots : arithmetic_slots counter_world nat nat counter_error := {|
  numeric_types := {| same_operand_type := λ _ x y, Nat.eqb x y;
                      derived_operand := λ _ _ _, false |};
  ordinary_handler := λ _ _ _, None;
  inplace_handler := λ _ _ _, None;
  call_numeric := λ _ _ _ _ _ _ _, False;
  sequence_table := λ _ x, match x with
    | 0 => Some (SequenceSlots None None None None)
    | _ => Some (SequenceSlots None None (Some 7) (Some 8))
    end;
  call_concat := λ _ _ _ _ _ _, False;
  repeat_count := λ x w out after, x = 0 /\ out = index_answer (counter_behavior w) /\
      after = after_index w;
  call_repeat := λ s x n w out after, s = 7 /\ x = 1 /\ out = Returned 2 /\ after = after_repeat n w;
  binary_error := λ _ _ _ w e after, e = UnsupportedProduct /\ after = w
|}.

Definition counter_operators := slot_operators counter_slots.
Definition product_out how mode : api_result nat counter_error :=
  match how, mode with
  | InPlace, _ => Raised UnsupportedProduct
  | Ordinary, FailedIndex => Raised IndexFailure
  | Ordinary, _ => Returned 2
  end.
Definition product_world how mode :=
  match how, mode with
  | InPlace, _ => initial_counter mode
  | Ordinary, Twice => CounterWorld Twice [1;2] (Some [1;2;1;2])
  | Ordinary, NegativeOne => CounterWorld NegativeOne [1;2] (Some [])
  | Ordinary, FailedIndex => CounterWorld FailedIndex [1;2] None
  end.

Lemma counter_product how mode out after :
  binary_call counter_operators (Binary Multiply how) 0 1 (initial_counter mode) out after <->
  out = product_out how mode /\ after = product_world how mode.
Proof.
  have Hroute : binary_call counter_operators (Binary Multiply how) 0 1 (initial_counter mode)
      out after <-> fallback_call counter_operators (Binary Multiply how) 0 1
        (initial_counter mode) out after.
  { rewrite /binary_call /ordinary_call. destruct how; simpl; by rewrite !phase_empty. }
  rewrite Hroute sequence_exact. destruct how.
  - change (chain (repeat_count counter_slots 0) (call_repeat counter_slots 7 1)
      (initial_counter mode) out after <-> out = product_out Ordinary mode /\
      after = product_world Ordinary mode).
    split.
    + intros (r & mid & (_ & -> & ->) & Hnext). destruct mode;
        [| |done]; by destruct Hnext as (_ & _ & -> & ->).
    + intros [-> ->]. exists (index_answer mode), (after_index (initial_counter mode)).
      by destruct mode.
  - split; [by intros (e & -> & -> & ->)|by intros [-> ->]; exists UnsupportedProduct].
Qed.
