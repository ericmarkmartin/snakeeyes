From Stdlib Require Import List ssreflect Setoid.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram FrameScopes Evaluation EvalBuiltins
  EvalStages EvalProgram EvalSurface EvalScene.
Import ListNotations.

Definition expected_selection k :=
  match k with
  | Supplied => direct
  | SuppliedModule => previous
  | InstallModule => replacement
  | _ => ambient
  end.
Definition outcome k :=
  match k with
  | InstallModule => Returned new_marker
  | Implicit | Alias => Returned global_id
  | Distinct => Returned local_id
  | ReturnCode => Returned code_id
  | ReturnFunction => Returned function_id
  | LookupFailure => Raised lookup_error
  | BuildFailure => Raised build_error
  | MissingArgument => Raised arity_error
  | BodyFailure => Raised body_error
  | _ => Returned old_marker
  end.
Definition events k :=
  let probe := [Probe global_id] in
  let create := [Construct code_id global_id (expected_selection k)] in
  let ns := match k with Distinct => local_id | _ => global_id end in
  let prepare := [Prepare function_id ns] in
  let drop := [Release function_id (pending (outcome k))] in
  match k with
  | LookupFailure => probe
  | BuildFailure => probe ++ create
  | MissingArgument => probe ++ create ++ prepare ++ drop
  | InstallModule => probe ++ [Install] ++ create ++ prepare ++ [Dispatch;Evict] ++ drop
  | _ => probe ++ create ++ prepare ++ [Dispatch] ++ drop
  end.
Definition final k := Scene k (binding (initial k))
  (match k with InstallModule => true | _ => false end)
  (match k with LookupFailure | BuildFailure => None | _ => Some (expected_selection k) end)
  (events k).

Theorem recorded k : EvalProgram.run services (input k) (initial k) = (outcome k,final k).
Proof. by destruct k; vm_compute. Qed.

(* Using the module projection before the lookup would retain a
   different dictionary. The installed module itself is no longer
   in the table at the point the caller receives its marker. *)
Lemma rebound :
  project (initial InstallModule) module_id = Some previous ∧
  EvalProgram.find services global_id (initial InstallModule) =
    (Returned replacement,Scene InstallModule Imported true None [Probe global_id;Install]) ∧
  selection (final InstallModule) = Some replacement ∧
  binding (final InstallModule) = Absent ∧ outcome InstallModule = Returned new_marker.
Proof. by repeat split. Qed.

Section Surface.
  Variable sc : scopes scene bool nat nat.
  Definition model := EvalSurface.model services sc shape_of dictionary mapping.
  Lemma admissible k : valid model (initial k) (input k) Evaluation.empty.
  Proof.
    unfold valid. split; first done. split.
    - change (mapping (initial k) (locals (input k))). destruct k; first [by left|by right].
    - split; first done. exists (layout k). split; first done.
      split; [apply Nat.le_0_l|done].
  Qed.

  Theorem exact k out t :
    eval_code model (input k) (initial k) out t ↔ out = outcome k ∧ t = final k.
  Proof.
    pose proof (EvalSurface.run_ok services sc shape_of dictionary mapping (input k)
      (initial k) out t) as H. by rewrite recorded in H.
  Qed.
End Surface.
