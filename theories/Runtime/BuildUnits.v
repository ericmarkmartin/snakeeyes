From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed Integral Codecs WideText
  BuildValue BuildScalar BuildStrings BuildGroup BuildSequence BuildMap BuildPlan.

(* The runtime works with logical inputs. A binding specifies argument
   representations and the resources required for each case. *)
Inductive item (O D : Type) :=
  | Reference (mode : ownership) (value : option O)
  | Scalar (form : BuildScalar.form) (number : Z)
  | StringInput (data : BuildStrings.input)
  | Callback (request : D).
Arguments Reference {O D} _ _.
Arguments Scalar {O D} _ _.
Arguments StringInput {O D} _.
Arguments Callback {O D} _.

Record model (W O E : Type) := Model {
  objects : build_model W O E;
  replace_error : E -> E -> W -> W -> Prop;
  dictionaries : mapping W O E;
  integers : integral_model W O E;
  byte_codec : codec_model W O E;
  wide : wide_model W O E
}.
Arguments Model {W O E} _ _ _ _ _ _.
Arguments objects {W O E} _.
Arguments replace_error {W O E} _.
Arguments dictionaries {W O E} _.
Arguments integers {W O E} _.
Arguments byte_codec {W O E} _.
Arguments wide {W O E} _.

Section Model.
  Context {W O E D A : Type}.
  Variable m : model W O E.
  Local Notation task := (effect W O E).
  Variable callback : D -> task.

  Definition run (u : item O D) : task :=
    match u with
    | Reference _ (Some x) => succeed x
    | Reference _ None => null_input (objects m) None
    | Scalar form number => scalar (integers m) (byte_codec m) (form,number)
    | StringInput a => convert (byte_codec m) (wide m) (none_value (objects m)) a
    | Callback d => callback d
    end.

  Definition arrays := storage (objects m).
  Definition execute (interpret : A -> item O D) (p : plan A) : task :=
    evaluate (objects m) (replace_error m) arrays (dictionaries m)
      (λ a, run (interpret a)) p.

  Theorem callback_alone interpret a d :
    interpret a = Callback d -> execute interpret (Arg a EndPlan) = callback d.
  Proof. intros H. rewrite /execute top_single H. done. Qed.

  Theorem null_alone interpret a mode :
    interpret a = Reference mode None ->
    execute interpret (Arg a EndPlan) = reject (null_error (objects m)).
  Proof. intros H. rewrite /execute top_single H. done. Qed.

  (* Explicit parentheses and the top-level rule agree for any two
     children, including a nested dictionary followed by a converter. *)
  Theorem top_tuple interpret p :
    2 <= count p -> execute interpret p = execute interpret (Block TupleGroup p EndPlan).
  Proof. by apply top_many. Qed.
End Model.
