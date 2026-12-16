From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result ContextManager.
From SnakeEyes.Palladium Require Import Phases PhaseRuns.

(* Seven independently implemented jobs. A concrete language can
   install its own call, lookup, truth and cleanup interpreters. *)
Record manager_jobs (State Id A E : Type) := ManagerJobs {
  lookup_job : manager_method * Id -> sequential_job State (api_result Id E);
  release_job : Id -> sequential_job State unit;
  enter_job : Id -> sequential_job State (api_result Id E);
  block_job : Id -> sequential_job State (api_result A E);
  exit_job : Id * api_result A E -> sequential_job State (api_result Id E);
  verdict_job : E * Id -> sequential_job State (api_result bool E);
  restore_job : Id * E * api_result bool E -> sequential_job State unit
}.
Arguments ManagerJobs {State Id A E} _ _ _ _ _ _ _.
Arguments lookup_job {State Id A E} _.
Arguments release_job {State Id A E} _.
Arguments enter_job {State Id A E} _.
Arguments block_job {State Id A E} _.
Arguments exit_job {State Id A E} _.
Arguments verdict_job {State Id A E} _.
Arguments restore_job {State Id A E} _.

(* The finite tags specify exactly which references cross each
   subcall. In particular the saved exit is never looked up again. *)
Inductive manager_phase (Id A E : Type) :=
  | BindEnter (manager : Id)
  | BindExit (manager enter : Id)
  | DropUnusedEnter (manager enter : Id) (error : E)
  | DropManager (manager : Id) (bound : api_result (Id * Id) E)
  | CallEnter (enter saved : Id)
  | DropOnError (saved : Id) (error : E)
  | ExecuteBlock (saved value : Id)
  | CallExit (saved : Id) (reason : api_result A E)
  | ReleaseExit (saved reply : Id) (value : A)
  | ReleaseReply (reply : Id) (value : A)
  | TestReply (saved : Id) (original : E) (reply : Id)
  | RestoreScope (saved : Id) (original : E) (verdict : api_result bool E).
Arguments BindEnter {Id A E} _.
Arguments BindExit {Id A E} _ _.
Arguments DropUnusedEnter {Id A E} _ _ _.
Arguments DropManager {Id A E} _ _.
Arguments CallEnter {Id A E} _ _.
Arguments DropOnError {Id A E} _ _.
Arguments ExecuteBlock {Id A E} _ _.
Arguments CallExit {Id A E} _ _.
Arguments ReleaseExit {Id A E} _ _ _.
Arguments ReleaseReply {Id A E} _ _.
Arguments TestReply {Id A E} _ _ _.
Arguments RestoreScope {Id A E} _ _ _.

Section Machine.
  Context {State Id A E : Type}.
  Local Notation tag := (manager_phase Id A E).
  Local Notation outcome := (api_result (completion A) E).

  Definition manager_answer (phase : tag) : Type :=
    match phase with
    | BindEnter _ | BindExit _ _ | CallEnter _ _ | CallExit _ _ => api_result Id E
    | ExecuteBlock _ _ => api_result A E
    | TestReply _ _ _ => api_result bool E
    | _ => unit
    end.

  Definition next_manager (p : tag) : manager_answer p -> outcome + tag :=
    match p as p' return manager_answer p' -> outcome + tag with
    | BindEnter x => λ out,
        match out with
        | Returned f => inr (BindExit x f)
        | Raised e => inr (DropManager x (Raised e))
        end
    | BindExit x f => λ out,
        match out with
        | Returned saved => inr (DropManager x (Returned (f,saved)))
        | Raised e => inr (DropUnusedEnter x f e)
        end
    | DropUnusedEnter x _ e => λ _, inr (DropManager x (Raised e))
    | DropManager _ bound => λ _,
        match bound with
        | Returned (f,saved) => inr (CallEnter f saved)
        | Raised e => inl (Raised e)
        end
    | CallEnter f saved => λ out,
        match out with
        | Returned v => inr (ExecuteBlock saved v)
        | Raised e => inr (DropOnError saved e)
        end
    | DropOnError _ e => λ _, inl (Raised e)
    | ExecuteBlock saved _ => λ reason, inr (CallExit saved reason)
    | CallExit saved reason => λ out,
        match reason, out with
        | Returned a, Returned obj => inr (ReleaseExit saved obj a)
        | Returned _, Raised e => inr (DropOnError saved e)
        | Raised e, Returned obj => inr (TestReply saved e obj)
        | Raised e, Raised replacement => inr (RestoreScope saved e (Raised replacement))
        end
    | ReleaseExit _ obj a => λ _, inr (ReleaseReply obj a)
    | ReleaseReply _ a => λ _, inl (Returned (Completed a))
    | TestReply saved e _ => λ verdict, inr (RestoreScope saved e verdict)
    | RestoreScope _ e verdict => λ _, inl (resolve_exception e verdict)
    end.

  Variable jobs : manager_jobs State Id A E.

  Definition manager_work (p : tag) : sequential_job State (manager_answer p) :=
    match p as p' return sequential_job State (manager_answer p') with
    | BindEnter x => lookup_job jobs (EnterMethod,x)
    | BindExit x _ => lookup_job jobs (ExitMethod,x)
    | DropUnusedEnter _ f _ | DropManager f _ | DropOnError f _ |
      ReleaseExit f _ _ | ReleaseReply f _ => release_job jobs f
    | CallEnter f _ => enter_job jobs f
    | ExecuteBlock _ v => block_job jobs v
    | CallExit f r => exit_job jobs (f,r)
    | TestReply _ e v => verdict_job jobs (e,v)
    | RestoreScope f e verdict => restore_job jobs (f,e,verdict)
    end.

  Definition manager_part := phase_job manager_answer manager_work next_manager.
  Definition manager_program x := manager_part (BindEnter x).
End Machine.
