From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CacheScene ReloadRunner ReloadScene.

Definition probe key := [Read key; Drop primary None].
Definition hook key err :=
  [Create; ReadBuiltins; FetchHook; Import key] ++
  (match err with None => [Drop none_value None] ++ probe key | Some _ => [] end) ++
  [Drop globals_id err; Drop builtins_id err; Drop callable_id err; Drop fromlist_id err].
Definition load err := [Decode] ++ hook decoded err ++ [Drop decoded err].

Definition outcome k :=
  match k with
  | BadSpec => Raised init_error
  | BadFallback => Raised wait_error
  | BadMethod => Raised type_error
  | ExplicitNone => Raised flag_error
  | _ => Returned (obj k)
  end.

Definition acquire k :=
  probe interned ++
  match k with
  | Absent => load None
  | BadFallback => load (Some wait_error)
  | ExplicitNone => []
  | BadSpec => [Spec original; Drop original (Some init_error); Trim init_error]
  | Replaced => [Spec original] ++ probe interned ++
      [Drop replacement None; Drop original None] ++ load None
  | _ => [Spec original] ++ probe interned ++ [Drop original None]
  end.

Definition target k :=
  match k with Absent | Replaced => supplied | ExplicitNone => none_value | _ => original end.
Definition method k :=
  match k with
  | BadSpec | BadFallback => []
  | _ => [Invoke (obj k) (target k); Drop (target k) (pending (outcome k))]
  end.
Definition final_slot k :=
  match k with
  | Absent | Replaced => Fresh
  | Shared => Missing
  | _ => library_at k
  end.
Definition final k := State (final_slot k) false (acquire k ++ method k).

Definition response k := match k with BadParent => Raised wait_error | _ => outcome k end.
Definition installed_after k :=
  match k with BadParent | Shared | BadMethod => false | _ => true end.
Definition trace k :=
  match k with
  | BadParent => hook name (Some wait_error)
  | _ => hook name None ++ acquire k ++ method k ++ [Drop (obj k) (pending (outcome k))]
  end.
Definition delivered k := State (final_slot k) (installed_after k) (trace k).

Theorem recorded k :
  run_reload (fixture k) (obj k) (start k) = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

Theorem recorded_both k :
  run_both (fixture k) name (start k) = (response k,delivered k).
Proof. destruct k; by vm_compute. Qed.

Corollary retire_before_import :
  acquire Replaced = probe interned ++ [Spec original] ++ probe interned ++
    [Drop replacement None; Drop original None] ++ load None.
Proof. reflexivity. Qed.

Corollary pending_on_both_releases :
  trace BadMethod = hook name None ++ acquire BadMethod ++
    [Invoke module_object original; Drop original (Some type_error);
     Drop module_object (Some type_error)].
Proof. reflexivity. Qed.

Corollary shared_reply :
  response Shared = Returned original ∧ slot (delivered Shared) = Missing ∧
    installed (delivered Shared) = false ∧
    trace Shared = hook name None ++ acquire Shared ++
      [Invoke original original; Drop original None; Drop original None].
Proof. done. Qed.
