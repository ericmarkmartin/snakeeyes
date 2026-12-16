From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionRename Normalize Flow Conditional.

(* A generator takes the next free slot and a compile-time consumer of
   its result. Both arms get their own residual code. Slots allocated
   after a decision can therefore be reused in the other arm. *)
Definition generator Name A :=
  nat -> (A -> nat -> Flow.script (temporary Name)) -> Flow.script (temporary Name).

Section Generate.
  Context {Name : Type}.

  Definition keep {A} (x : A) : generator Name A := λ n k, k x n.
  Definition emit_then {A B} (first : generator Name A) (rest : A -> generator Name B)
      : generator Name B := λ n k, first n (λ x m, rest x m k).

  Fixpoint emit_many {A B} (gen : A -> generator Name B) (args : list A)
      : generator Name (list B) :=
    match args with
    | [] => keep []
    | x :: rest => emit_then (gen x) (λ i,
        emit_then (emit_many gen rest) (λ slots, keep (i :: slots)))
    end.

  Definition save_fresh (e : Expr.expression (temporary Name)) : generator Name nat :=
    λ n k, Flow.Save (inr n) e (k n (S n)).

  (* The service is a rooted constant of this code object. It is an
     ordinary callable on the stack and may itself reenter Python. *)
  Variable service_slot : nat.
  Definition call_truth (i : nat) : Expr.expression (temporary Name) :=
    Expr.Call (Expr.Constant service_slot) [read_slot i].
  Definition choose_next {A} (i : nat) (yes no : generator Name A) : generator Name A :=
    λ n k, Flow.Decide (call_truth i) (yes n k) (no n k).
  Definition guard_next (take : bool) i (other : generator Name nat) :=
    if take then choose_next i other (keep i) else choose_next i (keep i) other.

  Fixpoint generate (e : Conditional.term Name) : generator Name nat :=
    match e with
    | Conditional.Strict s => save_fresh (rename_locals inl s)
    | Conditional.IfElse t x y => emit_then (generate t) (λ i,
        choose_next i (generate x) (generate y))
    | Conditional.Guard take x y => emit_then (generate x) (λ i,
        guard_next take i (generate y))
    | Conditional.GetAttr x key => emit_then (generate x) (λ i,
        emit_then (generate key) (λ j, save_fresh (Expr.GetAttr (read_slot i) (read_slot j))))
    | Conditional.Call f args => emit_then (generate f) (λ i,
        emit_then (emit_many generate args) (λ slots,
          save_fresh (Expr.Call (read_slot i) (read_slot <$> slots))))
    | Conditional.RawLength x => emit_then (generate x) (λ i,
        save_fresh (Expr.RawLength (read_slot i)))
    | Conditional.BoxInteger x => emit_then (generate x) (λ i,
        save_fresh (Expr.BoxInteger (read_slot i)))
    end.

  Definition generate_return e :=
    generate e 0 (λ i _, Flow.Finish (Expr.Return (read_slot i))).
  Definition generate_routine {Id} (code : Id) params table e :=
    Flow.Routine code (inl <$> params) table (generate_return e).
End Generate.
