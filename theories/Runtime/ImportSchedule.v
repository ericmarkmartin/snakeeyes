From Stdlib Require Import String List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ImportLevel
  CacheScene ImportSurface ImportRunner ImportScene.
Require SnakeEyes.Runtime.CacheSchedule.
Import ListNotations.
Local Open Scope list_scope.

Definition outcome k :=
  match k with
  | Ordinary Empty | Ordinary Swap | Ordinary Remove | Ordinary Reroute
  | RetireInstalls => Returned replacement
  | Ordinary NoSpec | Ordinary NoFlag => Returned original
  | Ordinary SelfTable => Returned primary
  | Ordinary AllAlias | LoaderReturnsName => Returned name
  | Ordinary StoredNone | Ordinary BadFlag => Raised flag_error
  | Ordinary BadFirst | Ordinary BadSecond | AuditRaises => Raised key_error
  | Ordinary BadSpec | LoaderRaises => Raised init_error
  | Ordinary BadTruth => Raised type_error
  | Ordinary BadWait => Raised wait_error
  | AuditInstalls => Returned transient
  | LoaderReturnsNone => Returned none_value
  end.

Definition final_slot k :=
  match k with
  | Ordinary Empty | Ordinary Remove | RetireInstalls => New
  | AuditInstalls => Brief
  | AuditRaises | LoaderReturnsName => Missing
  | LoaderRaises | LoaderReturnsNone => Blocked
  | Ordinary m => CacheSchedule.last_slot m
  end.

Definition calls k :=
  let m := policy_for k in
  let index := List.length (CacheSchedule.expected m) in
  let both first next := [Auditing name index first;Loading name index next] in
  match k with
  | Ordinary StoredNone | LoaderReturnsNone => both Blocked Blocked
  | Ordinary Swap | Ordinary Reroute | RetireInstalls => both New New
  | Ordinary Empty | Ordinary Remove | LoaderRaises | LoaderReturnsName =>
      both Missing Missing
  | AuditInstalls => both Missing Brief
  | AuditRaises => [Auditing name index New]
  | Ordinary _ => []
  end.

(* Convert the independently specified cache-status trace to the
   import trace. A stable hit loses the caller's status-test release
   and gains a name and a result release. A failed recheck inserts the
   name release before the original and the frame trim. *)
Definition expected k :=
  let m := policy_for k in
  let prefix := CacheSchedule.expected m in
  let head n := firstn (List.length prefix - n) prefix in
  match outcome k with
  | Returned x =>
      let observed := match calls k with [] => head 1 | _ => prefix end in
      observed ++ [Release name None;Release x None]
  | Raised e =>
      match calls k,m with
      | [],BadFirst => prefix ++ [Release name (Some e);Trim e]
      | [],_ => head 2 ++ [Release name (Some e);Release original (Some e);Trim e]
      | _,_ => prefix ++ [Release name (Some e);Trim e]
      end
  end.

Definition final k :=
  let m := policy_for k in
  State k (Scene m (final_slot k) true
    (match m with Reroute => true | _ => false end) (expected k)) (calls k).

Theorem recorded k :
  run_import services name (begin_case k) = (outcome k,final k).
Proof. destruct k as [m| | | | | |]; first destruct m. all: by vm_compute. Qed.

Lemma direct_name k :
  spelling services (begin_case k) name = Some (Metadata.ascii "_snakeeyes_direct"%string).
Proof. done. Qed.

Theorem exact k :
  effect_at (import_object (public services) (Some name) None None None 0)
    (begin_case k) (outcome k) (final k).
Proof.
  pose proof (direct_at services name _ (begin_case k) (direct_name k)
    ltac:(discriminate) eq_refl) as Hstep.
  by rewrite recorded in Hstep.
Qed.
