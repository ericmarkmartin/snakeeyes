From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods VectorArguments
  VectorCall VectorForward VectorCases ObjectArguments.

(* A callable is passed as both positional values. In a method call
   the receiver also supplies the single explicit positional value. *)
Inductive alias_call := Echo | Initial (mode : vector_mode) | Rebound.

Definition alias_kind c := match c with Echo => FunctionEntry | _ => MethodEntry end.
Definition actual_ids c := match c with Echo => [4;4;4] | _ => [6;9;6] end.
Definition loan_ids c := match c with Echo => [4] | _ => [6;9] end.
Definition vector_ids c := match c with Echo => [4;4;4] | _ => [9;6;6] end.
Definition target_id c := match c with Echo => 4 | _ => 9 end.
Definition tail_ids c := match c with Echo => [4;4] | _ => [6;6] end.

Definition explicit_self := VectorArgs [6] [].
Definition bound_then mode := after_function (Target 4 None) explicit_self (vm_initial mode).
Definition initial_call c :=
  match c with
  | Echo => before_vector VectorSuccess
  | Initial mode => before_vector mode
  | Rebound => bound_then VectorSuccess
  end.

Definition alias_result c : api_result nat vector_error :=
  match c with
  | Echo => Returned 4
  | Initial GetterRaises => Raised GetterError
  | Initial FunctionRaises => Raised FunctionError
  | _ => Returned 6
  end.

Definition final_call c :=
  match c with
  | Echo => vector_log (initial_call Echo) (FunctionArgs (VectorArgs [4;4] []))
  | Initial GetterRaises => vm_initial GetterRaises
  | Initial mode => bound_then mode
  | Rebound => after_function (Target 4 (Some 6)) (method_input 6 explicit_self)
      (bound_then VectorSuccess)
  end.

Lemma alias_route c :
  arrange (alias_kind c) (actual_ids c) = Some (target_id c,tail_ids c) ∧
  vector_ids c = target_id c :: tail_ids c.
Proof. by destruct c. Qed.

Lemma alias_allowed c : allowed vm (alias_kind c) (initial_call c) (actual_ids c).
Proof. destruct c; [by repeat constructor| |]; split; [by repeat constructor|by left|by repeat constructor|by left]. Qed.

Lemma alias_trace c :
  effect_at (invoke_objects vm (alias_kind c) (actual_ids c))
    (initial_call c) (alias_result c) (final_call c).
Proof.
  destruct c as [|[]|].
  - exact (vm_function (initial_call Echo) (VectorArgs [4;4] [])).
  - exact (callback_first VectorSuccess explicit_self ltac:(done)).
  - exact (callback_lookup_error explicit_self).
  - exact (callback_first FunctionRaises explicit_self ltac:(done)).
  - exact (direct_projection 6 true explicit_self (initial_call Rebound) (eq_refl _)).
Qed.

Lemma two_alias_calls :
  final_call (Initial VectorSuccess) = initial_call Rebound ∧
  vector_events (final_call Rebound) =
    [BindAt 6; ReleaseDescriptor None;
     FunctionArgs (VectorArgs [6] []); ReleaseFunction (Target 4 None) None;
     FunctionArgs (VectorArgs [6;6] []); ReleaseFunction (Target 4 (Some 6)) None].
Proof. done. Qed.
