From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame Block.

(* A-normal form with an explicit local for each evaluated node. User
   variables and generated slots are disjoint, even for numeric names.
   A plan records the emitted bindings, an address or address list for
   its result, and the next unused slot. *)
Definition temporary (Name : Type) := (Name + nat)%type.
Record listing (Name A : Type) := Listing {
  statements : bindings (temporary Name);
  result_slot : A;
  unused : nat
}.
Arguments Listing {Name A} _ _ _.
Arguments statements {Name A} _.
Arguments result_slot {Name A} _.
Arguments unused {Name A} _.

Definition plan Name A := nat -> listing Name A.

Section Planning.
  Context {Name : Type}.

  Definition existing {A} (x : A) : plan Name A :=
    λ n, Listing [] x n.
  Definition splice {A B} (first : plan Name A) (then_do : A -> plan Name B) : plan Name B :=
    λ n, let a := first n in
          let b := then_do (result_slot a) (unused a) in
          Listing (statements a ++ statements b) (result_slot b) (unused b).

  Fixpoint schedule {A B} (compile : A -> plan Name B) (xs : list A) : plan Name (list B) :=
    match xs with
    | [] => existing []
    | x :: rest => splice (compile x) (λ v,
        splice (schedule compile rest) (λ vs, existing (v :: vs)))
    end.

  Definition assign (e : Expr.expression (temporary Name)) : plan Name nat :=
    λ n, Listing [(inr n,e)] n (S n).
  Definition read_slot (i : nat) : Expr.expression (temporary Name) :=
    Expr.Local (inr i).

  (* GetAttr and Call both evaluate the left operand first. Any global
     lookup is an effect here, even if the key spells a builtin name. *)
  Fixpoint normalize (e : Expr.expression Name) : plan Name nat :=
    match e with
    | Expr.Local name => assign (Expr.Local (inl name))
    | Expr.Constant i => assign (Expr.Constant i)
    | Expr.NameLiteral i => assign (Expr.NameLiteral i)
    | Expr.Global i => assign (Expr.Global i)
    | Expr.GetAttr obj name =>
        splice (normalize obj) (λ x,
          splice (normalize name) (λ k,
            assign (Expr.GetAttr (read_slot x) (read_slot k))))
    | Expr.Call callee args =>
        splice (normalize callee) (λ f,
          splice (schedule normalize args) (λ vs,
            assign (Expr.Call (read_slot f) (read_slot <$> vs))))
    | Expr.Scalar z => assign (Expr.Scalar z)
    | Expr.RawLength obj =>
        splice (normalize obj) (λ x, assign (Expr.RawLength (read_slot x)))
    | Expr.BoxInteger scalar =>
        splice (normalize scalar) (λ x, assign (Expr.BoxInteger (read_slot x)))
    end.
End Planning.

Definition normalize_body {Name Id} (b : expression_body Name Id) :=
  let 'Expr.Return e := body_statement b in
  let l := normalize e 0 in
  Block (statements l) (Body (code_identity b) (inl <$> formals b)
    (body_pool b) (Expr.Return (read_slot (result_slot l)))).

Lemma normalized_roots {Name Id} (b : expression_body Name Id) :
  body_roots (returning (normalize_body b)) = body_roots b.
Proof. unfold normalize_body. by destruct (body_statement b). Qed.
