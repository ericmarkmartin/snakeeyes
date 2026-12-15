From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Attributes ContextManager Methods
  ManagerProfile ManagerScript ManagerRun CheckGraph.

(* Concrete identities in a checked graph. 3 is the manager class,
   4 its instance, 5 the enter method, 6 the original exit method, and
   7 a shadowing instance field also installed on the class by the body.
   8 and 9 are the values returned by enter and exit. 10 is both the
   outer handled exception and the one raised by the body. Wrong calls
   or arguments raise 13, distinct from all expected outcomes. *)
Inductive manager_case :=
  | NoEnter | NoExit | EnterRaises | NormalExit | NormalExitRaises
  | SuppressError | PropagateError | ExitRaises | TruthRaises | DirectExit.

Definition demo_policy := ManagerPolicy 1 2 (λ _, 12) (λ _, []).

Definition demo_class c :=
  let fields := match c with
    | NoEnter => {[method_name ExitMethod := 6]}
    | NoExit => {[method_name EnterMethod := 5]}
    | _ => {[method_name EnterMethod := 5; method_name ExitMethod := 6]}
    end in
  ObjectRecord 0 (ClassBases []) fields [].

Definition demo_metaclass := ObjectRecord 0 (ClassBases []) ∅ [].
Definition demo_heap c : object_heap nat :=
  let ordinary cls := Some (ObjectRecord cls Ordinary ∅ []) in
  let method := ordinary 1 in
  let value := ordinary 0 in
  let exit := match c with DirectExit => value | _ => method end in
  <[0 := Some demo_metaclass]> (<[1 := Some demo_metaclass]> (<[2 := Some demo_metaclass]>
    (<[3 := Some (demo_class c)]> (<[4 := Some (ObjectRecord 3 Ordinary
      {[method_name ExitMethod := 7]} [])]> (<[5 := method]> (<[6 := exit]> (<[7 := method]>
        {[8 := value; 9 := value; 10 := value; 11 := value;
          12 := value; 13 := value; 14 := value]}))))))).

Lemma demo_closed c : heap_closed (demo_heap c).
Proof. apply check_closed_exact. destruct c; vm_compute; reflexivity. Qed.

Definition expected_receiver c :=
  match c with DirectExit => None | _ => Some 4 end.

Definition check_target (target : method_target nat) f x :=
  bool_decide ((method_function target, leading_argument target) = (f,x)).

Definition demo_enter c target : api_result nat nat :=
  if check_target target 5 (Some 4)
  then match c with EnterRaises => Raised 14 | _ => Returned 8 end
  else Raised 13.

Definition demo_body c (x : nat) : api_result unit nat :=
  if bool_decide (x = 8)
  then match c with NormalExit | NormalExitRaises => Returned tt | _ => Raised 10 end
  else Raised 13.

Definition check_arguments c (args : exit_arguments nat nat) :=
  match c,args with
  | NormalExit, NoException | NormalExitRaises, NoException => true
  | NormalExit, _ | NormalExitRaises, _ => false
  | _, Handling 10 0 10 None => true
  | _, _ => false
  end.

Definition demo_exit c target args :=
  if check_target target 6 (expected_receiver c) && check_arguments c args
  then match c with NormalExitRaises | ExitRaises => Raised 14 | _ => Returned 9 end
  else Raised 13.

Definition demo_truth c (e x : nat) :=
  if bool_decide ((e,x) = (10,9)) then match c with
    | SuppressError | DirectExit => Returned true
    | PropagateError => Returned false
    | TruthRaises => Raised 11
    | _ => Raised 13
    end
  else Raised 13.

Definition demo_script (c : manager_case) : manager_script nat.
Proof.
  refine (ManagerScript nat [8;9;10;11;13;14] 3 7
    (demo_enter c) (demo_body c) (demo_exit c) (demo_truth c) _ _ _ _).
  - intros t. rewrite /demo_enter. destruct (check_target _ _ _), c; simpl; set_solver.
  - intros x. rewrite /demo_body. destruct (bool_decide _), c; simpl; set_solver.
  - intros t args. rewrite /demo_exit. destruct (_ && _) eqn:Hok, c; simpl; set_solver.
  - intros e x. rewrite /demo_truth. destruct (bool_decide _), c; simpl; set_solver.
Defined.

Definition expected_outcome c : api_result (completion unit) nat :=
  match c with
  | NoEnter | NoExit => Raised 12
  | EnterRaises | NormalExitRaises | ExitRaises => Raised 14
  | NormalExit => Returned (Completed tt)
  | SuppressError | DirectExit => Returned Suppressed
  | PropagateError => Raised 10
  | TruthRaises => Raised 11
  end.

Definition expected_exit_field c :=
  match c with NoExit => None | NoEnter | EnterRaises => Some 6 | _ => Some 7 end.

Definition demo_run c := manager_run demo_policy (demo_script c) 4 (demo_heap c).

Lemma demo_outcome c : (demo_run c).1 = expected_outcome c.
Proof. destruct c; vm_compute; reflexivity. Qed.

Lemma demo_exit_updated c :
  class_field (demo_run c).2 (parent_order demo_policy) 4 (method_name ExitMethod)
    = expected_exit_field c.
Proof. destruct c; vm_compute; reflexivity. Qed.

Lemma demo_step c :
  with_context (script_model demo_policy (demo_script c)) (script_body (demo_script c))
    4 (demo_heap c) (expected_outcome c) (demo_run c).2.
Proof.
  apply manager_run_exact. rewrite -(demo_outcome c). fold (demo_run c). by destruct (demo_run c).
Qed.
