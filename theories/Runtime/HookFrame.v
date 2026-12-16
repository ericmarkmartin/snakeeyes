From Stdlib Require Import String List ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects OnError EffectProgram GuardProgram
  Lookup Names Modules FrameScopes ImportCache RelativeNames ImportLevel Metadata
  ImportHooks CacheProgram Ledger CacheLedger HookLedger.
Import ListNotations.
Local Open Scope string_scope.

(* With a current frame, acquire globals and use them to read builtins.
   Without one, acquire builtins and construct globals from them.
   Both routes transfer (globals,builtins) to the next stage. *)
Inductive route := InFrame | Standalone.
Definition arrange {O} which (x y : O) :=
  match which with InFrame => (x,y) | Standalone => (y,x) end.

Section Pair.
  Context {W O E : Type}.
  Definition acquire which (drop : O -> option E -> W -> W -> Prop)
      (initial : effect W O E) (read : O -> effect W O E) :=
    chain initial (λ x,chain (on_error drop x (read x))
      (λ y,succeed (arrange which x y))).

  Definition run_pair which (drop : O -> option E -> W -> W)
      (initial : EffectProgram.program W O E) (read : O -> EffectProgram.program W O E) :=
    bind initial (λ x,bind (guard drop x (read x))
      (λ y,ret (arrange which x y))).

  Lemma pair_ok which drop initial read first observe :
    implements initial first -> (∀ x,implements (read x) (observe x)) ->
    implements (acquire which (EffectProgram.released drop) initial read)
      (run_pair which drop first observe).
  Proof.
    intros Hfirst Hread. apply bind_ok; first done.
    intros. apply bind_ok; [apply guard_ok, Hread|intros; apply ret_ok].
  Qed.
End Pair.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation give := (issued_roots Some).

  Lemma track_pair which release drop (initial : effect S Id Id) (read : Id -> effect S Id Id)
      (first : effect W Id Id) (observe : Id -> effect W Id Id) :
    consumes (λ x,{[+ x +]}) release drop ->
    tracks ∅ give initial first -> (∀ x,tracks ∅ give (read x) (observe x)) ->
    tracks ∅ pair_roots (acquire which release initial read)
      (acquire which drop first observe).
  Proof.
    intros Hd Hfirst Hread. apply (track_chain _ give); [exact Hfirst| |done].
    intros x. change (give (Returned x)) with (∅ ⊎ {[+ x +]} : gmultiset Id).
    rewrite left_id. apply (track_chain _ (guarded Some {[+ x +]})).
    - exact (track_guarded Some _ _ _ _ _ _ Hd (Hread x)).
    - intros y. apply track_step. destruct which; simpl; multiset_solver.
    - done.
  Qed.
End Accounting.

Section Full.
  Context {W A O P E : Type}.
  Variable m : hooks W A O P E.
  Local Notation ops := (module_ops (registry (resolution (engine m)))).
  Local Notation drop := (release_value ops).
  Local Notation here := (FrameScopes.lookup (frames m) Globals).

  Lemma in_frame w g out after :
    here w = Some g ->
    environment m w out after ↔
      acquire InFrame drop (succeed g)
        (λ x,get (lookups (names ops)) Item x (builtins_key m)) w out after.
  Proof.
    intros Hg. unfold environment. rewrite Hg. split.
    - intros H. by exists (Returned g),w.
    - by intros (r & u & [-> ->] & H).
  Qed.

  Lemma standalone w out after :
    here w = None ->
    environment m w out after ↔
      acquire Standalone drop
        (import_bytes (engine m) (ascii "builtins") None None None 0)
        (fake_globals m) w out after.
  Proof. intros H. by unfold environment; rewrite H. Qed.
End Full.
