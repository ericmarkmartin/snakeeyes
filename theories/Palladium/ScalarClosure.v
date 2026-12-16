From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Ssize Length.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionFrame
  Block BlockCompiler BlockObservation BlockRefinement.

(* Internal scalar entry points may capture a list of object
   identities. The receiver is the last argument, even when it
   also appears among the captured arguments. *)
Record scalar_closure (Name Id : Type) := ScalarClosure {
  scalar_body : local_block Name Id;
  scalar_captures : list Id
}.
Arguments ScalarClosure {Name Id} _ _.
Arguments scalar_body {Name Id} _.
Arguments scalar_captures {Name Id} _.

Definition closure_roots {Name Id} (c : scalar_closure Name Id) :=
  body_roots (returning (scalar_body c)) ++ scalar_captures c.
Definition closure_inputs {Name Id} (c : scalar_closure Name Id) x :=
  scalar_captures c ++ [x].

Definition scalar_exit {Id max} (out : api_result (length_value max) Id) :=
  tagged_exit (λ n, ScalarValue (length_Z n)) out.

(* Only successes require a bounded scalar. A checked scalar tag
   alone says nothing about the sign or the implementation bound. *)
Definition length_format {Id} (max : Z) (r : expression_result Id) :=
  match r with
  | Returned (ScalarValue n) => (0 <= n <= max)%Z
  | Returned (ObjectValue _) => False
  | Raised _ => True
  end.

Lemma length_representation {Id} max (r : expression_result Id) :
  length_format max r <-> ∃ out : api_result (length_value max) Id, r = scalar_exit out.
Proof.
  split.
  - destruct r as [[x|z]|e]; first done.
    + intros Hz. by exists (Returned (make_length z Hz)).
    + intros _. by exists (Raised e).
  - intros ([n|e] & ->); last done. split; [apply length_nonnegative|apply ssize_range].
Qed.

Lemma scalar_exit_pending {Id max} (out : api_result (length_value max) Id) :
  pending (scalar_exit out) = pending out.
Proof. by destruct out. Qed.

Section Method.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable max : Z.
  Variable c : scalar_closure Name Id.
  Local Notation b := (scalar_body c).
  Local Notation table := (body_pool (returning b)).
  Local Notation args x := (closure_inputs c x).

  (* The actual relation is obtained from machine traces. It
     deliberately says nothing about progress or the possibility
     of a different, ill-formed outcome. Both are checked separately. *)
  Definition scalar_method x : effect W (length_value max) Id :=
    λ w out after, ∃ program,
      lower_block b (args x) = Some program ∧
      block_effect api table program (body_inputs (args x)) w (scalar_exit out) after.

  Lemma scalar_method_source x w out after :
    scalar_method x w out after <->
    is_Some (lower_block b (args x)) ∧
    block_operation api b (args x) w (scalar_exit out) after.
  Proof.
    split.
    - intros (program & Hcode & Hrun). split; first by exists program.
      by apply (compile_block _ _ _ _ _ _ _ Hcode).
    - intros [[program Hcode] Hrun]. exists program. split; first done.
      by apply (compile_block _ _ _ _ _ _ _ Hcode) in Hrun.
  Qed.
End Method.
