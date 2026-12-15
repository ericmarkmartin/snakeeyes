From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Text Calls VectorArguments.
Local Open Scope Z_scope.

(* The identity of code is independent of both the object containing a
   method and the address of its definition. *)
Record method_def (Fn : Type) := MethodDef {
  method_name : text;
  method_code : Fn;
  method_flags : Z;
  method_doc : option text
}.
Arguments MethodDef {Fn} _ _ _ _.
Arguments method_name {Fn} _.
Arguments method_code {Fn} _.
Arguments method_flags {Fn} _.
Arguments method_doc {Fn} _.

Inductive convention :=
  | VarArgs | VarKeywords | NoArgs | OneArg
  | FastArgs | FastKeywords | DefiningClass.

(* Coexistence and binding bits do not determine the call ABI. *)
Definition convention_of flags :=
  match Z.land flags 655 with
  | 1 => Some VarArgs
  | 3 => Some VarKeywords
  | 4 => Some NoArgs
  | 8 => Some OneArg
  | 128 => Some FastArgs
  | 130 => Some FastKeywords
  | 642 => Some DefiningClass
  | _ => None
  end.

Definition class_method flags := Z.testbit flags 4.
Definition static_method flags := Z.testbit flags 5.
Definition coexist flags := Z.testbit flags 6.
Definition needs_class flags := Z.testbit flags 9.

Definition module_method {Fn} (d : method_def Fn) :=
  class_method (method_flags d) = false /\ static_method (method_flags d) = false.

Definition convention_route c :=
  match c with VarArgs | VarKeywords => CallSlot | _ => VectorCall end.

Definition accepts {O} c (a : vector_args O) :=
  match c with
  | NoArgs => positional_count a = 0%nat /\ vector_keywords a = nil
  | OneArg => positional_count a = 1%nat /\ vector_keywords a = nil
  | VarArgs | FastArgs => vector_keywords a = nil
  | _ => True
  end.

Inductive invalid_method := BadCallFlags | MissingClass | UnexpectedClass.
Inductive check := Accepted (c : convention) | Rejected (why : invalid_method).

Definition check_method {Fn O} (d : method_def Fn) (cls : option O) :=
  match convention_of (method_flags d), cls with
  | None, _ => Rejected BadCallFlags
  | Some DefiningClass, None => Rejected MissingClass
  | Some DefiningClass, Some _ => Accepted DefiningClass
  | Some c, None => Accepted c
  | Some _, Some _ => Rejected UnexpectedClass
  end.

Lemma class_required {Fn O} (d : method_def Fn) (cls : option O) c :
  check_method d cls = Accepted c ->
  convention_of (method_flags d) = Some c /\
  (c = DefiningClass <-> exists x, cls = Some x).
Proof.
  unfold check_method. destruct (convention_of _) as [[]|], cls; try discriminate;
    intros [= <-]; split; first done.
  all: split; intros H; first [discriminate|reflexivity|by eexists|by destruct H as [x [=]]].
Qed.

Lemma static_one {Fn} name (code : Fn) doc :
  let d := MethodDef name code 40 doc in
  convention_of (method_flags d) = Some OneArg /\ static_method (method_flags d) = true /\
    ~ module_method d.
Proof. simpl. split; first done. split; first done. by intros [_ [=]]. Qed.

Lemma method_class {Fn O} name (code : Fn) doc (cls : O) :
  let d := MethodDef name code 642 doc in
  check_method d (Some cls) = Accepted DefiningClass /\
  check_method d (None : option O) = Rejected MissingClass.
Proof. done. Qed.
