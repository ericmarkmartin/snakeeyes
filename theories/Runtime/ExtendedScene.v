From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Objects Evaluation VectorArguments EvalScene
  EvalBuiltins EvalInvocation InvocationProgram ExtendedVectorProgram ExtendedStages ExtendedProgram.
Import ListNotations.

(* A reserved pool of object identities is shared with EvalScene.
   The callback state records the live allocation and event order.
   Aliasing is independent of the labels assigned to the two tuples. *)
Definition memory_error := 1.
Definition value := 3.
Definition left_key := 4.
Definition right_key := 5.
Definition kw_defaults := 6.
Definition cells := 7.
Definition defaults_tuple := 8.
Definition names_tuple := 9.

Inductive scenario :=
  | Positional | Aliases | ReturnDefaults
  | DefaultsError | LookupError | NamesError | NoStorage
  | FunctionError | Duplicate | BodyError.

Definition env := Env code_id global_id None.
Definition keywords k :=
  match k with
  | Positional => []
  | Duplicate => [(left_key,value);(left_key,value)]
  | _ => [(left_key,value);(right_key,value)]
  end.
Definition args k := VectorArgs [value] (keywords k).
Definition params k := Params (args k) [value;value] (Some kw_defaults) (Some cells).
Definition input k : ExtendedStages.request nat := (env,params k).

Inductive event :=
  | Defaults (values : list nat)
  | Lookup (g : nat)
  | Names (count : nat)
  | Reserve (capacity : nat)
  | Install (x : nat) (keys values : list nat)
  | Construct (fields : descriptor nat)
  | Prepare (frame : setup nat)
  | Dispatch
  | Release (x : nat) (err : option nat) (active : option nat)
  | Free (capacity : nat).

Record scene := Scene {
  mode : scenario;
  active : option nat;
  history : list event
}.
Definition initial k := Scene k None [].
Definition log s e := Scene (mode s) (active s) (history s ++ [e]).

Definition make_defaults ds s :=
  (match mode s with DefaultsError => Raised memory_error | _ => Returned defaults_tuple end,
    log s (Defaults ds)).
Definition find g s :=
  (match mode s with LookupError => Raised EvalScene.lookup_error | _ => Returned (@None nat) end,
    log s (Lookup g)).

Definition new_tuple n s :=
  (match mode s with NamesError => Raised memory_error | _ => Returned names_tuple end,
    log s (Names n)).
Definition allocate n s :=
  let t := log s (Reserve n) in
  match mode s with
  | NoStorage => (false,t)
  | _ => (true,Scene (mode t) (Some n) (history t))
  end.
Definition install x ks vs s := log s (Install x ks vs).
Definition drop x err s := log s (Release x err (active s)).
Definition free n s := Scene (mode s) None (history s ++ [Free n]).

Definition make fields s :=
  (match mode s with FunctionError => Raised build_error | _ => Returned function_id end,
    log s (Construct fields)).

(* The preparation callback checks the actual vector, so a repeated
   name is rejected even if the two values denote the same object. *)
Definition enter (a : setup nat) s :=
  (if bool_decide (NoDup (vector_keys a.1.2)) then Returned tt else Raised arity_error,
    log s (Prepare a)).
Definition resume (_ : unit) s :=
  (match mode s with
   | BodyError => Raised body_error
   | ReturnDefaults => Returned defaults_tuple
   | _ => Returned value
   end,log s Dispatch).

Definition services : ExtendedProgram.callbacks scene unit nat := {|
  ExtendedProgram.defaults_tuple := make_defaults;
  ExtendedProgram.names := {| lookup := find; fallback := λ _,ambient;
                              EvalBuiltins.dictionary := λ _ _,None |};
  storage := {| ExtendedVectorProgram.new_tuple := new_tuple;
                ExtendedVectorProgram.allocate := allocate;
                fill := install; ExtendedVectorProgram.drop := drop; deallocate := free |};
  code := {| InvocationProgram.construct := make; InvocationProgram.prepare := enter;
             InvocationProgram.resume := resume |}
|}.
