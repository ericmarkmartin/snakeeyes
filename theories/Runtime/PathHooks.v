From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Dictionary Mutation Names Indexed Calls.
Import ListNotations.
Local Open Scope Z_scope.

Inductive attribute := ImporterCache | PathHooks.
Inductive issue := Missing (field : attribute) | BadHooks | BadCache.

Definition attribute_name field : text :=
  match field with
  | ImporterCache => [112;97;116;104;95;105;109;112;111;114;116;101;114;95;99;97;99;104;101]
  | PathHooks => [112;97;116;104;95;104;111;111;107;115]
  end.

Record hook_model (W O E : Type) := {
  sysdict : W -> O;
  attributes : name_model W O E;
  lists : array_model W O E;
  none_object : O;
  route : W -> O -> call_route;
  invoke_hook : call_route -> O -> O -> effect W O E;
  declined : E -> bool;
  clear : E -> W -> W -> Prop;
  failure : issue -> W -> E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments sysdict {W O E} _.
Arguments attributes {W O E} _.
Arguments lists {W O E} _.
Arguments none_object {W O E} _.
Arguments route {W O E} _.
Arguments invoke_hook {W O E} _.
Arguments declined {W O E} _.
Arguments clear {W O E} _.
Arguments failure {W O E} _.
Arguments release {W O E} _.

Section Hooks.
  Context {W O E : Type}.
  Variable m : hook_model W O E.
  Let ns := attributes m.
  Let dicts := dictionaries ns.

  Definition required field : effect W O E := fun w =>
    chain (name_lookup ns DictName (sysdict m w) (attribute_name field))
      (fun item => match item with
       | None => reject (failure m (Missing field))
       | Some x => succeed x
       end) w.

  Definition current_hook hooks i : effect W O E := fun w out after =>
    exists current, contents (lists m) ListPayload w hooks = Some current /\
      array_read (lists m) current w (Z.of_nat i) out after.

  Definition call hook path : effect W O E := fun w out after =>
    let kind := route m w hook in
    invoke_hook m kind hook path w out after /\
    match out with Returned _ => kind <> NotCallable | Raised _ => True end.

  Definition store cache path obj :=
    write_call (writes ns) DictWrite cache path (Some obj).

  Definition save cache path obj : effect W O E := fun w out after =>
    exists status mid, store cache path obj w status mid /\
      match status with
      | Returned _ => out = Returned obj /\ after = mid
      | Raised e => out = Raised e /\ release m obj (Some e) mid after
      end.

  (* The initial length bounds the loop. Each borrowed hook is fetched
     from the current list, so mutation may replace or remove a future
     hook. Only ImportError and its subclasses permit continuing. *)
  Fixpoint search cache hooks path (i remaining : nat) : effect W O E :=
    match remaining with
    | 0%nat => succeed (none_object m)
    | S more => chain (current_hook hooks i) (fun hook w out after =>
        exists result mid, call hook path w result mid /\
          match result with
          | Returned obj => save cache path obj mid out after
          | Raised e =>
              if declined m e then exists cleared,
                clear m e mid cleared /\ search cache hooks path (S i) more cleared out after
              else out = Raised e /\ after = mid
          end)
    end.

  (* The negative cache marker is installed before invoking any hook.
     No later store is performed on exhaustion or an unhandled error. *)
  Definition find cache hooks path count :=
    chain (lookup_value dicts cache path) (fun hit =>
      match hit with
      | Some x => succeed x
      | None => chain (store cache path (none_object m))
          (fun _ => search cache hooks path 0 count)
      end).

  Inductive checked cache hooks path w : api_result O E -> W -> Prop :=
  | RejectHooks e after :
      contents (lists m) ListPayload w hooks = None ->
      failure m BadHooks w e after -> checked cache hooks path w (Raised e) after
  | RejectCache items e after :
      contents (lists m) ListPayload w hooks = Some items ->
      ~ dictionary dicts w cache -> failure m BadCache w e after ->
      checked cache hooks path w (Raised e) after
  | Valid items out after :
      contents (lists m) ListPayload w hooks = Some items ->
      dictionary dicts w cache -> find cache hooks path (length items) w out after ->
      checked cache hooks path w out after.

  Definition get_importer path :=
    chain (required ImporterCache) (fun cache =>
      cleanup (release m) cache (chain (required PathHooks) (fun hooks =>
        cleanup (release m) hooks (checked cache hooks path)))).

  (* Sufficient conditions for a callback-free cache hit, including a
     cached Python None. They do not constrain any other path. *)
  Definition stable_hit path w obj :=
    exists cache hooks items,
      (forall r mid, required ImporterCache w r mid -> r = Returned cache /\ mid = w) /\
      (forall r mid, required PathHooks w r mid -> r = Returned hooks /\ mid = w) /\
      contents (lists m) ListPayload w hooks = Some items /\ dictionary dicts w cache /\
      (forall r mid, lookup_value dicts cache path w r mid -> r = Returned (Some obj) /\ mid = w) /\
      (forall mid, release m hooks None w mid -> mid = w) /\
      (forall mid, release m cache None w mid -> mid = w).

  Lemma checked_hit cache hooks path w obj items out after :
    contents (lists m) ListPayload w hooks = Some items -> dictionary dicts w cache ->
    (forall r mid, lookup_value dicts cache path w r mid -> r = Returned (Some obj) /\ mid = w) ->
    checked cache hooks path w out after -> out = Returned obj /\ after = w.
  Proof.
    intros Hhooks Hcache Hhit Hchecked. inversion Hchecked; subst; try congruence; try contradiction.
    match goal with H : find _ _ _ _ _ _ _ |- _ =>
      destruct H as (r & mid & Hlookup & Hresult);
      destruct (Hhit _ _ Hlookup) as [-> ->]; exact Hresult end.
  Qed.

  Lemma cached path w obj out after :
    stable_hit path w obj -> get_importer path w out after -> out = Returned obj /\ after = w.
  Proof.
    intros (cache & hooks & items & Hcache & Hhooks & Hlist & Hdict & Hhit & Hh & Hc).
    intros (r & mid & Hget & Hrest). destruct (Hcache _ _ Hget) as [-> ->].
    destruct Hrest as (released & (r & mid & Hget' & Hrest) & Hdrop).
    destruct (Hhooks _ _ Hget') as [-> ->].
    destruct Hrest as (done & Hchecked & Hrelease).
    destruct (checked_hit _ _ _ _ _ _ _ _ Hlist Hdict Hhit Hchecked) as [-> ->].
    rewrite (Hh _ Hrelease) in Hdrop. by split; [|apply Hc].
  Qed.

  Lemma empty_hooks cache hooks path w out after :
    (forall r mid, lookup_value dicts cache path w r mid -> r = Returned None /\ mid = w) ->
    find cache hooks path 0 w out after ->
    (exists e, out = Raised e /\ store cache path (none_object m) w (Raised e) after) \/
    (out = Returned (none_object m) /\ store cache path (none_object m) w (Returned tt) after).
  Proof.
    intros Hmissing (r & mid & Hget & Hrest). destruct (Hmissing _ _ Hget) as [-> ->].
    destruct Hrest as ([[]|e] & ready & Hset & Hnext); destruct Hnext as [-> ->]; auto.
    left. by exists e.
  Qed.
End Hooks.
