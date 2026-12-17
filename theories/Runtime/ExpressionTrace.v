From Stdlib Require Import List String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata FrameScopes Compilation
  CompilerStages CompilerScene ExpressionSurface ExpressionScene.
Require SnakeEyes.Runtime.EvalScene SnakeEyes.Runtime.EvalTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* Source bytes are labels for the separately specified services.
   The schedules describe faults and callbacks. No parsing theorem is assumed. *)
Inductive example :=
  | SameGlobals | SameCode | Injected | BodyError | LookupError | BuildError
  | ReadError | ArenaError | AuditError | ParseError | EmitError.
Definition raw k :=
  match k with
  | SameGlobals => ascii "globals()"
  | SameCode => ascii "current()"
  | Injected => ascii "(evict(), marker)[1]"
  | BodyError => ascii "1/0"
  | AuditError => ascii "denied()"
  | ParseError => ascii "1/"
  | _ => ascii "1"
  end.
Definition path k :=
  match k with
  | SameCode => ascii "code-alias"
  | Injected => ascii "inject"
  | BodyError => ascii "body-error"
  | AuditError => ascii "audit-test"
  | _ => ascii "test"
  end.
Definition arguments k : inputs := (raw k,path k).
Definition fault k :=
  match k with
  | ReadError => PathFailure
  | ArenaError => NoMemory
  | AuditError => Refused
  | ParseError => Malformed
  | EmitError => Unwritable
  | _ => Normal
  end.
Definition body k :=
  match k with
  | SameGlobals => EvalScene.Implicit
  | SameCode => EvalScene.ReturnCode
  | BodyError => EvalScene.BodyFailure
  | LookupError => EvalScene.LookupFailure
  | BuildError => EvalScene.BuildFailure
  | _ => EvalScene.Ambient
  end.
Definition installs k := match k with Injected => true | _ => false end.
Definition initial k := State (CompilerScene.initial (fault k))
  (EvalScene.initial (body k)) (installs k) None.

Definition outcome k :=
  match k with
  | ReadError => Raised path_error
  | ArenaError => Raised arena_error
  | AuditError => Raised denied
  | ParseError => Raised parse_error
  | EmitError => Raised emit_error
  | Injected => Returned EvalScene.new_marker
  | _ => EvalTrace.outcome (body k)
  end.

Definition evaluation k :=
  match k with
  | Injected => EvalScene.Scene EvalScene.SuppliedModule EvalScene.Absent true
      (Some EvalScene.replacement)
      [EvalScene.Install;EvalScene.Probe EvalScene.global_id;
       EvalScene.Construct code_id EvalScene.global_id EvalScene.replacement;
       EvalScene.Prepare EvalScene.function_id EvalScene.global_id;
       EvalScene.Dispatch;EvalScene.Evict;EvalScene.Release EvalScene.function_id None]
  | _ => match fault k with
         | Normal => EvalTrace.final (body k)
         | _ => EvalScene.initial (body k)
         end
  end.

Definition compilation k :=
  let err := pending (outcome k) in
  let reserve := [Reserve] in
  let audit := [Audit (raw k) path_id] in
  let parse := [Analyze Expression] in
  let emit := [Produce Expression] in
  let close failure := [FreeArena failure;Drop path_id failure] in
  let eval := match k with
              | LookupError | BuildError => []
              | _ => [Drop EvalScene.function_id err]
              end in
  let rest :=
    match k with
    | ReadError => []
    | ArenaError => reserve ++ [Drop path_id err]
    | AuditError => reserve ++ audit ++ close err
    | ParseError => reserve ++ audit ++ parse ++ close err
    | EmitError => reserve ++ audit ++ parse ++ emit ++ close err
    | _ => reserve ++ audit ++ parse ++ emit ++ close None ++ eval ++ [Drop code_id err]
    end in
  Scene (fault k) None None (ReadName (path k) :: rest).

Definition saved k :=
  match k with
  | SameCode | BodyError => Some (Artifact Expression (raw k) (path k))
  | _ => None
  end.
Definition final k := State (compilation k) (evaluation k) (installs k) (saved k).

Theorem recorded k :
  ExpressionSurface.run services (arguments k) EvalScene.global_id (initial k) =
    (outcome k,final k).
Proof. by destruct k; vm_compute. Qed.

Theorem escaped k :
  k = SameCode ∨ k = BodyError ->
  filename (final k) code_id = Some (path k) ∧ issued (compiler_state (final k)) = None.
Proof. by intros [->| ->]. Qed.

Lemma released k x :
  (k = SameCode ∧ x = code_id) ∨ (k = BodyError ∧ x = EvalScene.body_error) ->
  artifact (release x None (final k)) code_id = None.
Proof. by intros [[-> ->]|[-> ->]]. Qed.

Theorem public sc k out t :
  Compilation.execute (model services sc) (raw k) (path k) EvalScene.global_id
    (initial k) out t ↔ out = outcome k ∧ t = final k.
Proof.
  have H := ExpressionSurface.run_ok services sc (matches sc) (certified sc)
    (arguments k) EvalScene.global_id (initial k) out t. by rewrite recorded in H.
Qed.
