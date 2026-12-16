From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack Interop CallStack.
From SnakeEyes.Palladium Require Import Lockstep SequentialEmbedding.

(* The handler result is final, on success or failure. Entering the
   handler transfers the pending exception into a fresh handled slot.
   Leaving restores the exact enclosing scope. The callback sees its
   scope while it runs and can use it to interpret a bare re-raise. *)
Inductive handler_term (T Id : Type) :=
  | InScope (caught : option Id) (current : T)
  | CatchException (e : Id)
  | LeaveHandler (e : Id) (answer : api_result Id Id)
  | ScopeResult (scope : handler_stack Id) (answer : api_result Id Id).
Arguments InScope {T Id} _ _.
Arguments CatchException {T Id} _.
Arguments LeaveHandler {T Id} _ _.
Arguments ScopeResult {T Id} _ _.

Definition current_scope {Id} (enclosing : handler_stack Id) (caught : option Id) :=
  match caught with
  | None => enclosing
  | Some e => push_frame (Some e) enclosing
  end.

Section Control.
  Context {T W Id : Type}.
  Local Notation term := (handler_term T Id).
  Local Notation state := (W * option Id)%type.
  Local Notation result := (api_result Id Id).
  Local Notation scope := (handler_stack Id).
  Variable inner : scope -> sequential T result state.
  Variable prior : scope.
  Variable recover : Id -> T.
  Local Notation active phase := (inner (current_scope prior phase)).

  Definition scope_answer (phase : option Id) (r : result) : term :=
    match phase with
    | None => match r with
              | Returned _ => ScopeResult prior r
              | Raised e => CatchException e
              end
    | Some e => LeaveHandler e r
    end.
  Definition run_scope (phase : option Id) (p : T) : term :=
    match result_of (active phase) p with
    | None => InScope phase p
    | Some out => scope_answer phase out
    end.

  (* Operations can inspect the active slot. A callback must restore
     that lexical scope on return. It can freely change the world
     and return with a different pending indicator. *)
  Inductive handler_advance : term -> state -> term -> state -> Prop :=
    | ScopeStep phase p σ q τ :
        advance (active phase) p σ q τ ->
        handler_advance (InScope phase p) σ (run_scope phase q) τ
    | CatchStep w e :
        handler_advance (CatchException e) (w,Some e)
          (run_scope (Some e) (recover e)) (w,None)
    | LeaveStep w e out :
        handler_advance (LeaveHandler e out) (w,pending out)
          (ScopeResult prior out) (w,pending out).

  Definition observed_scope (p : term) :=
    match p with ScopeResult s out => Some (s,out) | _ => None end.

  Lemma handler_laws :
    LanguageMixin (uncurry ScopeResult) observed_scope (quiet handler_advance).
  Proof.
    constructor; first by intros [s out].
    - intros [phase p|e|e out|s out] v Hv; try done. by injection Hv as <-.
    - intros a σ κ b τ forks (_ & _ & Hmove). by destruct Hmove.
  Qed.

  Definition handler_sequence :=
    Sequential (uncurry ScopeResult) observed_scope handler_advance handler_laws.
  Definition handler_language := sequential_language handler_sequence.

  Lemma scope_end phase out :
    run_scope phase (result_term (active phase) out) = scope_answer phase out.
  Proof.
    have Hval : result_of (active phase) (result_term (active phase) out) = Some out :=
      to_of_val (Λ:=sequential_language (active phase)) out.
    by rewrite /run_scope Hval.
  Qed.

  Lemma scope_context phase :
    sequential_context (active phase) handler_sequence (run_scope phase).
  Proof.
    constructor.
    - intros p H. by rewrite /run_scope H.
    - intros p σ q τ Hstep. have Hactive : result_of (active phase) p = None.
      { eapply (val_stuck (Λ:=sequential_language (active phase)) p σ [] q τ []). done. }
      rewrite /run_scope Hactive. by apply ScopeStep.
    - intros p σ d τ Hactive Hmove. rewrite /run_scope Hactive in Hmove.
      change (handler_advance (InScope phase p) σ d τ) in Hmove.
      inversion Hmove; subst. by eexists.
  Qed.
End Control.

Section Calls.
  Context {W Id Frame Native : Type}.
  Variable m : handler_stack Id -> call_semantics W Id Id Frame Native.

  (* Return the result of f on the given arguments. On any exception
     e, return the result of handle(e). Both sides use evaluated
     callable identities. This host operation does no name lookup
     or exception filtering of its own. *)
  Definition handled_call s f xs handle : effect W Id Id :=
    λ w out u,
      (∃ y, out = Returned y ∧ call (m s) f xs w out u) ∨
      ∃ e mid, call (m s) f xs w (Raised e) mid ∧
        call (m (push_frame (Some e) s)) handle [e] mid out u.
End Calls.
