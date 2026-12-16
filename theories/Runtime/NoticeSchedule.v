From Stdlib Require Import ssreflect.
From stdpp Require Import list sets.
From SnakeEyes.Runtime Require Import Result Effects CacheScene NoticeProgram NoticeScene.
Require SnakeEyes.Runtime.HookScene.

Definition hook fn raw result err :=
  [Create;ReadBuiltins;LookupHook fn;Invoke fn raw] ++
  (match err with None => [Drop result None;Read raw;Drop primary None] | Some _ => [] end) ++
  [Drop globals_id err;Drop builtins_id err;Drop fn err;Drop fromlist_id err].

Definition resolved := hook before_hook warning_key library None ++ [LookupDisplay library].
Definition presented fn err :=
  resolved ++ [Drop library None;Display fn;Drop fn err].

Definition warning k :=
  match k with
  | Ignored | Escalated => [Filter]
  | BrokenImport => hook before_hook warning_key library (Some wait_error)
  | BrokenGetter => resolved ++ [Drop library (Some flag_error)]
  | BrokenDisplay => presented handler (Some init_error)
  | _ => presented (display_fn k) None
  end.

Definition input k :=
  match k with
  | InvalidBytes | Escalated | BrokenDisplay => HookScene.invalid
  | _ => HookScene.encoded
  end.

Definition outcome k :=
  match k with
  | Ignored => Returned original
  | Escalated => Raised key_error
  | BrokenImport => Raised wait_error
  | BrokenGetter => Raised flag_error
  | BrokenDisplay => Raised init_error
  | InvalidBytes => Raised type_error
  | Shared => Returned library
  | Rebound | Finalizer => Returned replacement
  end.
Definition decoded fn := [Decode] ++ hook fn name none_value None ++ [Drop name None].
Definition final k :=
  match k with
  | Ignored => State false Old (warning k ++ decoded before_hook)
  | Rebound | Finalizer => State true New (warning k ++ decoded after_hook)
  | Shared => State true Library (warning k ++ decoded after_hook)
  | InvalidBytes => State true Empty (warning k ++ [Decode])
  | _ => State false Empty (warning k)
  end.

Theorem recorded k :
  NoticeProgram.run (fixture k) (input k) start = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

Corollary no_decode k :
  k = Escalated ∨ k = BrokenImport ∨ k = BrokenGetter ∨ k = BrokenDisplay ->
  Decode ∉ history (final k).
Proof.
  intros [-> | [-> | [-> | ->]]]; vm_compute; set_solver.
Qed.

Corollary released_before_lookup :
  history (final Finalizer) =
    resolved ++ [Drop library None;Display handler;Drop handler None] ++ decoded after_hook.
Proof. reflexivity. Qed.

Corollary getter_pending :
  history (final BrokenGetter) = resolved ++ [Drop library (Some flag_error)].
Proof. reflexivity. Qed.

Corollary shared_roots :
  history (final Shared) =
    resolved ++ [Drop library None;Display library;Drop library None] ++ decoded after_hook ∧
  outcome Shared = Returned library.
Proof. done. Qed.
