From Stdlib Require Import List ZArith ssreflect Lia.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BuildValue
  BuildGroup BuildMap.

Inductive bracket := TupleGroup | ListGroup | DictGroup.
Inductive plan (A : Type) :=
  | EndPlan
  | Arg (a : A) (more : plan A)
  | Block (b : bracket) (inside more : plan A).
Arguments EndPlan {A}.
Arguments Arg {A} _ _.
Arguments Block {A} _ _ _.

Definition wrap (b : bracket) (body : text) : text :=
  match b with
  | TupleGroup => 40%Z :: body ++ [41%Z]
  | ListGroup => 91%Z :: body ++ [93%Z]
  | DictGroup => 123%Z :: body ++ [125%Z]
  end.

Section Syntax.
  Context {A B C : Type}.
  Implicit Types p : plan A.

  Fixpoint leaves p : list A :=
    match p with
    | EndPlan => []
    | Arg a more => a :: leaves more
    | Block _ inside more => leaves inside ++ leaves more
    end.

  Fixpoint render (unit : A -> text) p : text :=
    match p with
    | EndPlan => []
    | Arg a more => unit a ++ render unit more
    | Block b inside more => wrap b (render unit inside) ++ render unit more
    end.

  (* A worker sees one job per immediate child. An entire nested
     construction is one child, even when it uses no arguments. *)
  Fixpoint emit (leaf : A -> B) (build : bracket -> list B -> B) p : list B :=
    match p with
    | EndPlan => []
    | Arg a more => leaf a :: emit leaf build more
    | Block b inside more => build b (emit leaf build inside) :: emit leaf build more
    end.

  Fixpoint count p : nat :=
    match p with EndPlan => 0 | Arg _ more | Block _ _ more => S (count more) end.

  Lemma emitted_count leaf (build : bracket -> list B -> B) p :
    length (emit leaf build p) = count p.
  Proof. induction p; simpl; congruence. Qed.

End Syntax.

Fixpoint transform {A B} (f : A -> B) (p : plan A) : plan B :=
  match p with
  | EndPlan => EndPlan
  | Arg x more => Arg (f x) (transform f more)
  | Block b inside more => Block b (transform f inside) (transform f more)
  end.

Section Mapping.
  Context {A B C : Type}.
  Lemma emit_map (leaf : A -> B) (build : bracket -> list B -> B) (f : B -> C) (other : bracket -> list C -> C) p :
    (forall b xs, f (build b xs) = other b (f <$> xs)) ->
    f <$> emit leaf build p = emit (λ x, f (leaf x)) other p.
  Proof.
    intros H. induction p as [|a more IH|b inside IHin more IH]; first done.
    - exact (f_equal (cons (f (leaf a))) IH).
    - change (f (build b (emit leaf build inside)) :: (f <$> emit leaf build more) =
        other b (emit (λ x, f (leaf x)) other inside) :: emit (λ x, f (leaf x)) other more).
      by rewrite H IHin IH.
  Qed.
  Lemma emit_transform (f : A -> B) (leaf : B -> C) build p :
    emit leaf build (transform f p) = emit (λ a, leaf (f a)) build p.
  Proof. induction p; simpl; congruence. Qed.

  Lemma leaves_transform (f : A -> B) p :
    leaves (transform f p) = f <$> leaves p.
  Proof.
    induction p as [|a more IH|b inside HI more IH]; first done.
    - exact (f_equal (cons (f a)) IH).
    - by rewrite /= fmap_app HI IH.
  Qed.
End Mapping.

Section Semantics.
  Context {A W O E R : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable arrays : array_kind -> sequence W O E R.
  Variable maps : mapping W O E.
  Local Notation task := (effect W O E).

  Definition assemble b (jobs : list task) : task :=
    match b with
    | TupleGroup => group m replace (arrays TuplePayload) jobs
    | ListGroup => group m replace (arrays ListPayload) jobs
    | DictGroup => dictionary m replace maps jobs
    end.

  Definition evaluate (leaf : A -> task) (p : plan A) : task :=
    automatic m replace (arrays TuplePayload) (emit leaf assemble p).

  Lemma top_single leaf a : evaluate leaf (Arg a EndPlan) = leaf a.
  Proof. done. Qed.

  Lemma top_block leaf kind p :
    evaluate leaf (Block kind p EndPlan) = assemble kind (emit leaf assemble p).
  Proof. done. Qed.

  Lemma top_many leaf p :
    2 <= count p -> evaluate leaf p = evaluate leaf (Block TupleGroup p EndPlan).
  Proof.
    intros H. rewrite top_block /evaluate.
    have Hlen := emitted_count leaf assemble p.
    destruct (emit leaf assemble p) as [|j [|k jobs]]; simpl in Hlen; subst; try done.
    all: lia.
  Qed.
End Semantics.
