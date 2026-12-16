From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Codecs
  Modules ImportCache RelativeNames ImportLevel ImportHooks.
Import ListNotations.

(* The hook call borrows one globals occurrence and uses it in both
   argument positions. The frame's builtins survive the call without
   being passed as an extra argument. *)
Record hook_args (O : Type) := HookArgs {
  function : O;
  key : O;
  globals : O;
  fromlist : O
}.
Arguments HookArgs {O} _ _ _ _.
Arguments function {O} _.
Arguments key {O} _.
Arguments globals {O} _.
Arguments fromlist {O} _.

Record profile (W O E : Type) := {
  allocate : effect W O E;
  context : effect W (O * O) E;
  fetch : O -> effect W O E;
  invoke : hook_args O -> effect W O E;
  probe : O -> effect W (option O) E;
  missing : O -> W -> E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments allocate {W O E} _.
Arguments context {W O E} _.
Arguments fetch {W O E} _.
Arguments invoke {W O E} _.
Arguments probe {W O E} _.
Arguments missing {W O E} _.
Arguments release {W O E} _.

Section Import.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Local Notation drop := (release p).
  Local Notation drain := (release_all drop).

  (* PyImport_Import uses a lookup without an initialization check.
     Python None is an ordinary hit. A clean miss raises KeyError. *)
  Definition refresh name :=
    chain (probe p name) (λ hit,
      match hit with Some x => succeed x | None => reject (missing p name) end).

  Definition discard x : effect W unit E := cleanup drop x (succeed tt).

  Definition run_hook args :=
    chain (invoke p args) (λ x,chain (discard x) (λ _,refresh (key args))).

  Definition protected name xs (pair : O * O) :=
    chain (on_error drain [pair.1;pair.2] (fetch p pair.2)) (λ f,
      cleanup drain [pair.1;pair.2;f] (run_hook (HookArgs f name pair.1 xs))).

  Definition import_name name :=
    chain (allocate p) (λ xs,cleanup drop xs (chain (context p) (protected name xs))).

  Definition import_bytes (decode : text -> effect W O E) input :=
    chain (decode input) (λ name,cleanup drop name (import_name name)).
End Import.

Section Full.
  Context {W A O P E : Type}.
  Variable m : hooks W A O P E.
  Local Notation reg := (registry (resolution (engine m))).
  Local Notation ops := (module_ops reg).
  Definition project : profile W O E :=
    {| allocate := empty_from m; context := environment m; fetch := ImportHooks.fetch m;
       invoke := λ a,call m (function a) (key a) (globals a) (fromlist a);
       probe := find reg; missing := λ name,key_error m name None;
       release := release_value ops |}.

  Lemma import_exact name : import_name project name = import_key_object m name.
  Proof. reflexivity. Qed.
  Lemma bytes_exact input :
    import_bytes project (decode_call (codec_ops ops) UTF8 None) input =
    import_module m input.
  Proof. reflexivity. Qed.
End Full.
