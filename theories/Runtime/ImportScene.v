From Stdlib Require Import String List Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Metadata CacheProgram CacheScene ImportSurface.
Import ListNotations.
Local Open Scope list_scope.

(* Reuse all cache histories, including the mapping switch, failed
   recheck, truth and wait callbacks. The additional cases distinguish
   effects of retiring a stale candidate, auditing and loading. *)
Inductive scenario :=
  | Ordinary (k : mode)
  | RetireInstalls | AuditInstalls | AuditRaises | LoaderRaises
  | LoaderReturnsName | LoaderReturnsNone.

Definition policy_for k :=
  match k with
  | Ordinary m => m
  | RetireInstalls | LoaderRaises => Remove
  | AuditRaises => Swap
  | LoaderReturnsNone => StoredNone
  | AuditInstalls | LoaderReturnsName => Empty
  end.

(* Each hook records where it occurred in the cache history and which
   entry was visible at that exact point, before its own effect. *)
Inductive hook :=
  | Auditing (key time : nat) (slot : entry)
  | Loading (key time : nat) (slot : entry).

Record state := State {
  plan : scenario;
  cache : scene;
  imports : list hook
}.

Definition begin_case k := State k (start (policy_for k)) [].
Definition slot s := installed (cache s).
Definition time s := List.length (history (cache s)).
Definition install (s : scene) target :=
  Scene (policy s) target (read_once s) (redirected s) (history s).

Definition lift {A B} (op : A -> scene -> api_result B nat * scene) a s :=
  let r := op a (cache s) in
  (r.1, State (plan s) r.2 (imports s)).

Definition retire x err s :=
  let t := emit (cache s) (Release x err) in
  let after := match plan s with
    | RetireInstalls => if Nat.eqb x original then install t New else t
    | _ => t
    end in
  State (plan s) after (imports s).

Local Notation base := CacheScene.callbacks.
Definition operations : program state nat := {|
  mapping := λ s,mapping base (cache s);
  exact := λ s,exact base (cache s);
  null_object := none_value;
  spec_name := spec_key;
  flag_name := flag_key;
  query := λ route,lift (query base route);
  attribute := λ field,lift (attribute base field);
  evaluate := lift (evaluate base);
  invoke := lift (invoke base);
  dispose := retire;
  prune := λ e s,State (plan s) (emit (cache s) (Trim e)) (imports s)
|}.

Definition log s ev target :=
  State (plan s) (install (cache s) target) (imports s ++ [ev]).

Definition auditor key s :=
  let record := Auditing key (time s) (slot s) in
  match plan s with
  | AuditRaises => (Raised key_error,log s record Missing)
  | AuditInstalls => (Returned tt,log s record Brief)
  | _ => (Returned tt,log s record (slot s))
  end.

Definition loader key s :=
  let record := Loading key (time s) (slot s) in
  match plan s with
  | LoaderRaises => (Raised init_error,log s record Blocked)
  | LoaderReturnsName => (Returned name,log s record (slot s))
  | LoaderReturnsNone => (Returned none_value,log s record (slot s))
  | _ =>
      match slot s with
      | Missing => (Returned replacement,log s record New)
      | Blocked => (Raised flag_error,log s record Blocked)
      | Brief => (Returned transient,log s record Brief)
      | New => (Returned replacement,log s record New)
      | _ => (Returned original,log s record (slot s))
      end
  end.

Definition services : ImportSurface.callbacks state nat := {|
  cache_ops := operations;
  spelling := λ _ x,if Nat.eqb x name then Some (ascii "_snakeeyes_direct"%string) else None;
  notify := auditor;
  fetch := loader
|}.
