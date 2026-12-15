From Stdlib Require Import ZArith.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Language Sequences Analysis Infer Named MethodInfer.

(* An implementation can leave infinitely many primitive slots
   untouched. Enumerate only those keys whose behavior can differ. *)
Definition covers_table (keys : list length_slot)
    (implementations : length_slot -> option (hook * Z)) :=
  ∀ key, key ∉ keys -> implementations key = None.

Definition merge_dispatch {A} (merge : A -> A -> A) (a b : option A) :=
  match a, b with
  | Some left_exit, Some right_exit => Some (merge left_exit right_exit)
  | _, _ => None
  end.

Fixpoint dispatch_with {A} (merge : A -> A -> A) (keys : list length_slot)
    (hit : length_slot -> option A) (miss : option A) : option A :=
  match keys with
  | [] => miss
  | k :: rest => merge_dispatch merge (hit k) (dispatch_with merge rest hit miss)
  end.

Definition join_dispatch := merge_dispatch join_report.
Definition dispatch_options := dispatch_with join_report.

Section Dispatch.
  Variable mode : precision.
  Variable limit : Z.
  Variable family : array_kind.
  Variable implementations : length_slot -> option (hook * Z).
  Local Notation known := (one_read (method_read mode limit family implementations)).

  (* Each branch specializes the class before checking the body and
     its continuation. If none of the keys match, primitive dispatch
     keeps the payload and may fail, including on a missing slot. *)
  Definition read_unknown (keys : list length_slot) n
      (visit : facts -> report -> option report) : option report :=
    dispatch_options keys (λ k, known (Facts n (Some k)) visit)
      (one_read (primitive_read limit) (Facts n None) visit).

  Definition dynamic_read keys : read_step :=
    λ info visit,
      match known_slot info with
      | Some _ => known info visit
      | None => read_unknown keys (stored_count info) visit
      end.

  Definition inspect_dynamic {Name} `{EqDecision Name} keys :=
    named_paths (Name := Name) mode family (dynamic_read keys).
End Dispatch.

Global Instance length_slot_eq_dec : EqDecision length_slot.
Proof. solve_decision. Defined.

Definition method_table := list (length_slot * (hook * Z)).
Fixpoint table_lookup (rows : method_table) (key : length_slot) : option (hook * Z) :=
  match rows with
  | [] => None
  | (k, body) :: rest => if decide (key = k) then Some body else table_lookup rest key
  end.

Lemma table_complete (rows : method_table) : covers_table rows.*1 (table_lookup rows).
Proof.
  intros key. induction rows as [|[k body] rest IH]; first done.
  rewrite fmap_cons, not_elem_of_cons. simpl. intros [Hne Hrest].
  rewrite decide_False; first by apply IH. done.
Qed.

(* With an explicit table the enumeration follows by construction.
   Shadowed entries are checked against the selected first body. *)
Definition inspect_table {Name} `{EqDecision Name} mode limit family (rows : method_table) :=
  inspect_dynamic (Name := Name) mode limit family (table_lookup rows) rows.*1.
