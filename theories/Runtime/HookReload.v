From Stdlib Require Import String ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement Metadata Modules
  ImportCache RelativeNames ImportLevel ImportHooks.

(* A clean cache miss delegates to an ordinary import of importlib.
   Any object hit, including Python None, reaches method dispatch. *)
Definition lookup_or {W O E} (probe : effect W (option O) E)
    (load : effect W O E) :=
  chain probe (λ hit, match hit with Some obj => succeed obj | None => load end).

Definition library_name := ascii "importlib"%string.

Record profile (W O E : Type) := {
  identifier : O;
  read : O -> effect W (option O) E;
  load : effect W O E;
  call : O * O -> effect W O E;
  release : O -> option E -> W -> W -> Prop
}.
Arguments identifier {W O E} _.
Arguments read {W O E} _.
Arguments load {W O E} _.
Arguments call {W O E} _.
Arguments release {W O E} _.

Section Reload.
  Context {W O E : Type}.
  Variable p : profile W O E.

  Definition acquire := lookup_or (read p (identifier p)) (load p).
  Definition reload obj := chain acquire (λ lib,cleanup (release p) lib (call p (obj,lib))).
  Definition through (first : O -> effect W O E) key :=
    chain (first key) (λ obj,cleanup (release p) obj (reload obj)).

End Reload.

Section Preservation.
  Context {W O E : Type}.
  Variable p q : profile W O E.
  Record compatible := {
    lookup_ok : refines (read p (identifier p)) (read q (identifier q));
    load_ok : refines (load p) (load q);
    call_ok : ∀ a,refines (call p a) (call q a);
    release_ok : subrelease (release p) (release q)
  }.

  Theorem refines_reload obj : compatible -> refines (reload p obj) (reload q obj).
  Proof.
    intros H. apply refines_chain.
    - apply refines_chain; first exact (lookup_ok H).
      intros [x|]; [apply refines_same|apply (load_ok H)].
    - intros lib. apply refines_cleanup; [apply (release_ok H)|apply (call_ok H)].
  Qed.
  Theorem refines_through first second key :
    compatible -> refines (first key) (second key) ->
    refines (through p first key) (through q second key).
  Proof.
    intros H Hfirst. apply refines_chain; first done. intros x.
    apply refines_cleanup; [apply (release_ok H)|by apply refines_reload].
  Qed.
End Preservation.

Section Model.
  Context {W A O P E : Type}.
  Variable m : hooks W A O P E.
  Local Notation reg := (registry (resolution (engine m))).

  Definition project : profile W O E := {|
    identifier := importlib_key m;
    read := get_module reg;
    load := import_module m library_name;
    call := λ a,invoke_reload m a.2 a.1;
    release := release_value (module_ops reg)
  |}.

  Lemma library_exact : acquire project = library m.
  Proof. reflexivity. Qed.

  Lemma reload_exact obj : reload project obj = ImportHooks.reload m obj.
  Proof. reflexivity. Qed.

  Lemma through_exact key : through project (import_key_object m) key = import_reload m key.
  Proof. reflexivity. Qed.
End Model.
