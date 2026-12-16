From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop.

(* The caller and callee can use different code and saved-frame
   representations. A host chooses the sum of those representations.
   There is only one world and one pending exception at each step. *)
Inductive command (Id E Code Saved : Type) :=
| Continue (next : Code) (indicator : option E)
| Request (function : Id) (arguments : list Id) (caller : Saved)
| Respond (result : api_result Id E).
Arguments Continue {Id E Code Saved} _ _.
Arguments Request {Id E Code Saved} _ _ _.
Arguments Respond {Id E Code Saved} _.

Inductive control (Id E Code Saved : Type) :=
| Dispatching (function : Id) (arguments : list Id) (stack : list Saved)
| Executing (current : Code) (stack : list Saved)
| Returning (result : api_result Id E) (stack : list Saved)
| Finished (result : api_result Id E).
Arguments Dispatching {Id E Code Saved} _ _ _.
Arguments Executing {Id E Code Saved} _ _.
Arguments Returning {Id E Code Saved} _ _.
Arguments Finished {Id E Code Saved} _.

(* Only selection uses the shared call semantics. Internal transitions
   and return addresses are supplied by the implementations. In
   particular, the machine never consults the specified output relation. *)
Record procedures (W Id E Frame Native Code Saved : Type) := Procedures {
  select : Id -> list Id -> W -> destination Frame Native;
  begin_body : destination Frame Native -> Id -> list Id -> Code;
  progress_body : Code -> W * option E -> command Id E Code Saved -> W -> Prop;
  resume_body : Saved -> api_result Id E -> Code
}.
Arguments Procedures {W Id E Frame Native Code Saved} _ _ _ _.
Arguments select {W Id E Frame Native Code Saved} _.
Arguments begin_body {W Id E Frame Native Code Saved} _.
Arguments progress_body {W Id E Frame Native Code Saved} _.
Arguments resume_body {W Id E Frame Native Code Saved} _.

Section Protocol.
  Context {Id E Code Saved : Type}.
  Local Notation process := (control Id E Code Saved).
  Local Notation signal := (command Id E Code Saved).

  Definition completed (p : process) := match p with
    | Finished out => Some out
    | _ => None
    end.

  Definition transfer (act : signal) stack : process :=
    match act with
    | Continue q _ => Executing q stack
    | Request f xs k => Dispatching f xs (k :: stack)
    | Respond out => Returning out stack
    end.

  Definition indicator (act : signal) :=
    match act with
    | Continue _ err => err
    | Request _ _ _ => None
    | Respond out => pending out
    end.

  Context {W Frame Native : Type}.
  Variable p : procedures W Id E Frame Native Code Saved.
  Local Notation state := (W * option E)%type.

  Inductive stack_step : process -> state -> process -> state -> Prop :=
  | EnterBody f xs stack w :
      stack_step (Dispatching f xs stack) (w,None)
        (Executing (begin_body p (select p f xs w) f xs) stack) (w,None)
  | BodyStep code stack σ act after :
      progress_body p code σ act after ->
      stack_step (Executing code stack) σ (transfer act stack) (after,indicator act)
  | ResumeBody k stack w out :
      stack_step (Returning out (k :: stack)) (w,pending out)
        (Executing (resume_body p k out) stack) (w,pending out)
  | FinishBody w out :
      stack_step (Returning out []) (w,pending out) (Finished out) (w,pending out).

  Lemma executing_step c stack σ q τ :
    stack_step (Executing c stack) σ q τ <->
    ∃ act after, progress_body p c σ act after ∧ q = transfer act stack ∧ τ = (after,indicator act).
  Proof.
    split; first by inversion 1; subst; do 2 eexists.
    intros (act & after & Hprogress & -> & ->). by constructor.
  Qed.

  Lemma returning_step out stack w q τ :
    stack_step (Returning out stack) (w,pending out) q τ <->
    q = match stack with
        | [] => Finished out
        | k :: rest => Executing (resume_body p k out) rest
        end ∧ τ = (w,pending out).
  Proof.
    split; first by inversion 1. intros [-> ->]. destruct stack; constructor.
  Qed.
End Protocol.
