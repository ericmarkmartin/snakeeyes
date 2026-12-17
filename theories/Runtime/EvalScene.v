From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Evaluation EvalBuiltins EvalProgram.
Import ListNotations.

(* One evaluation. Identity 2 agrees with CompilerScene.code_id.
   These identities are available to services. The counted root
   ledger records ownership independently of this finite pool. *)
Definition code_id := 2.
Definition global_id := 10.
Definition local_id := 11.
Definition ambient := 12.
Definition direct := 13.
Definition module_id := 14.
Definition previous := 15.
Definition replacement := 16.
Definition function_id := 17.
Definition old_marker := 18.
Definition new_marker := 19.
Definition lookup_error := 20.
Definition build_error := 21.
Definition arity_error := 22.
Definition body_error := 23.

Definition pool : object_heap nat :=
  <[0 := Some (ObjectRecord 0 (ClassBases []) ∅ [])]>
    (gset_to_gmap (Some (ObjectRecord 0 Ordinary ∅ []))
      (list_to_set (seq 1 23) : gset nat)).
Lemma closed_pool : heap_closed pool.
Proof. apply check_closed_exact. by vm_compute. Qed.

Inductive scenario :=
  | Ambient | Supplied | SuppliedModule | InstallModule
  | Implicit | Alias | Distinct | ReturnCode | ReturnFunction
  | LookupFailure | BuildFailure | MissingArgument | BodyFailure.
Inductive slot := Absent | Mapping | Imported.
Inductive event :=
  | Probe (g : nat)
  | Install
  | Construct (co g b : nat)
  | Prepare (fn ns : nat)
  | Dispatch
  | Evict
  | Release (x : nat) (err : option nat).
Record scene := Scene {
  request : scenario;
  binding : slot;
  redirected : bool;
  selection : option nat;
  history : list event
}.
Definition log s e :=
  Scene (request s) (binding s) (redirected s) (selection s) (history s ++ [e]).
Definition input k := Env code_id global_id
  (match k with Alias => Some global_id | Distinct => Some local_id | _ => None end).
Definition layout k := Shape (match k with MissingArgument => 1 | _ => 0 end) 0.
Definition shape_of s x := if Nat.eqb x code_id then Some (layout (request s)) else None.
Definition dictionary (_ : scene) (x : nat) := x = global_id.
Definition mapping (_ : scene) (x : nat) := x = global_id ∨ x = local_id.
Definition initial k := Scene k
  (match k with Supplied => Mapping | SuppliedModule => Imported | _ => Absent end)
  false None [].

(* Equality on a colliding key can install a module. The module
   projection must observe the state after this callback. *)
Definition resolve g s :=
  let t := log s (Probe g) in
  match request s with
  | LookupFailure => (Raised lookup_error,t)
  | InstallModule =>
      (Returned (Some module_id),
        Scene InstallModule Imported true (selection t) (history t ++ [Install]))
  | _ => (Returned (match binding s with Absent => None | Mapping => Some direct
                                         | Imported => Some module_id end),t)
  end.
Definition project s x :=
  if Nat.eqb x module_id then Some (if redirected s then replacement else previous)
  else None.
Definition names : EvalBuiltins.callbacks scene nat := {|
  lookup := resolve; fallback := λ _,ambient; EvalBuiltins.dictionary := project
|}.

Definition make (d : descriptor nat) s :=
  let '(Constructor co g b _ _ _) := d in
  let t := log s (Construct co g b) in
  match request s with
  | BuildFailure => (Raised build_error,t)
  | _ => (Returned function_id,
      Scene (request t) (binding t) (redirected t) (Some b) (history t))
  end.

(* The activation records which of the two valid mappings was
   supplied. Dispatch observes the function's retained selection
   even if the body removes the module from its globals. *)
Definition enter (args : nat * nat) s :=
  let t := log s (Prepare args.1 args.2) in
  match request s with
  | MissingArgument => (Raised arity_error,t)
  | _ => (Returned (Nat.eqb args.2 local_id),t)
  end.
Definition marker s :=
  match selection s with
  | Some b => if Nat.eqb b replacement then new_marker else old_marker
  | None => old_marker
  end.
Definition execute (local : bool) s :=
  let t := log s Dispatch in
  match request s with
  | BodyFailure => (Raised body_error,t)
  | InstallModule =>
      let u := Scene (request t) Absent (redirected t) (selection t) (history t ++ [Evict]) in
      (Returned (marker u),u)
  | Implicit | Alias | Distinct => (Returned (if local then local_id else global_id),t)
  | ReturnCode => (Returned code_id,t)
  | ReturnFunction => (Returned function_id,t)
  | _ => (Returned (marker t),t)
  end.
Definition drop x err s := log s (Release x err).
Definition services : EvalProgram.callbacks scene bool nat := {|
  EvalProgram.names := names; build := make; prepare := enter;
  dispatch := execute; release := drop
|}.
