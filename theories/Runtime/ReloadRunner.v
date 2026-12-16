From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram CacheProgram CachePlain
  CacheRunner CachePair HookProgram HookRunner HookReload ReloadProgram.

Section Runner.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation h := (imports c).
  Local Notation p := (cache_ops h).
  Local Notation next := EffectProgram.bind.
  Local Notation m := (public c).
  Local Notation drop := (CacheProgram.dispose p).

  Definition cached := CachePair.project (get p (library_key c)).
  Definition fallback := run_bytes h (decode c) library_name.
  Definition library := next cached (λ hit,
    match hit with Some x => ret x | None => fallback end).
  Definition run_reload obj :=
    next library (λ lib,cleanup_with drop lib (reload_method c (obj,lib))).
  Definition run_both key :=
    next (run_import h key) (λ obj,cleanup_with drop obj (run_reload obj)).

  Lemma library_ok : implements (acquire m) library.
  Proof.
    apply bind_ok.
    - intros s. exact (get_plain p (spelling h) (library_key c) s ∅).
    - intros [x|]; [apply ret_ok|exact (bytes_ok h (decode c) library_name)].
  Qed.

  Theorem reload_ok obj : implements (reload m obj) (run_reload obj).
  Proof.
    apply bind_ok; [apply library_ok|intros; apply cleanup_ok,related_ok].
  Qed.

  Theorem both_ok key : implements (import_then_reload c key) (run_both key).
  Proof.
    apply bind_ok; [exact (import_ok h key)|intros; apply cleanup_ok,reload_ok].
  Qed.

  (* An error during validation, including a reentrant wait or second
     lookup, cannot trigger a fallback import or a method call. *)
  Corollary lookup_error obj s e t :
    cached s = (Raised e,t) -> run_reload obj s = (Raised e,t).
  Proof. intros Hbad. by rewrite /run_reload /library /EffectProgram.bind Hbad. Qed.

  Corollary hit obj s lib t :
    cached s = (Returned (Some lib),t) ->
    run_reload obj s = cleanup_with drop lib (reload_method c (obj,lib)) t.
  Proof. intros Hhit. by rewrite /run_reload /library /EffectProgram.bind Hhit. Qed.

  Corollary miss s t :
    cached s = (Returned None,t) -> library s = fallback t.
  Proof. intros Hmiss. by rewrite /library /EffectProgram.bind Hmiss. Qed.
End Runner.
