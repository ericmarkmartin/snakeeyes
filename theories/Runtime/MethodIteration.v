From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Protocol Iteration
  IteratorObjects IteratorDispatch Methods MethodProbe.

Definition iter_name : list Z := [95;95;105;116;101;114;95;95]%Z.
Definition aiter_name : list Z := [95;95;97;105;116;101;114;95;95]%Z.
Definition next_name : list Z := [95;95;110;101;120;116;95;95]%Z.
Definition anext_name : list Z := [95;95;97;110;101;120;116;95;95]%Z.
Definition getitem_name : list Z := [95;95;103;101;116;105;116;101;109;95;95]%Z.

Record iterator_methods (W Id E : Type) := IteratorMethods {
  sequence_objects : iterator_model W Id E;
  none_value : Id;
  fail_iteration : iteration_fault Id -> option E -> W -> E -> W -> Prop;
  absent_iteration_method : list Z -> Id -> option E -> W -> E -> W -> Prop;
  clear_iter_lookup : E -> W -> W -> Prop;
  drop_invalid : Id -> option E -> W -> W -> Prop
}.
Arguments sequence_objects {W Id E} _.
Arguments none_value {W Id E} _.
Arguments fail_iteration {W Id E} _.
Arguments absent_iteration_method {W Id E} _.
Arguments clear_iter_lookup {W Id E} _.
Arguments drop_invalid {W Id E} _.

Inductive iteration_handler (S : Type) := PythonIteration | NativeIteration (slot : S).
Arguments PythonIteration {S}.
Arguments NativeIteration {S} _.

Section Methods.
  Context `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : iterator_methods W Id E.
  Local Notation lookup := (find_special (method_attrs methods)).
  Local Notation probe := (probe_method methods).
  Local Notation call := (invoke_empty methods).
  Local Notation create x := (create_iterator (sequence_objects protocol) (ByIndex x)).
  Local Notation clear := (clear_iter_lookup protocol).
  Local Notation drop := (drop_target methods).

  Definition not_iterable x err : effect W Id E := reject (fail_iteration protocol (MissingIterator Synchronous x) err).
  Definition missing_iteration key x err : effect W Id E := reject (absent_iteration_method protocol key x err).

  (* The fallback first probes __getitem__ and drops its result without
     calling it. Sequence creation checks the source in the new world. *)
  Definition probe_sequence :=
    probe getitem_name (drop_then methods (λ x, create x)) not_iterable.

  Definition resume_sequence x (err : option E) : effect W Id E :=
    match err with
    | None => probe_sequence x
    | Some e => λ w out after, exists mid, clear e w mid /\ probe_sequence x mid out after
    end.

  Definition iter_ready x t :=
    if bool_decide (method_function t = none_value protocol)
    then drop_then methods (λ obj, not_iterable obj None) x t
    else call x t.

  Definition python_iter := probe iter_name iter_ready resume_sequence.

  (* Async lookup failures become a missing-method error. Both async
     slots propagate a failure raised by the method body unchanged. *)
  Definition async_method key := probe key call (missing_iteration key).

  Definition python_iterator kind :=
    match kind with
    | Synchronous => python_iter
    | Asynchronous => async_method aiter_name
    end.

  (* __next__ propagates a getter exception. Exhaustion is interpreted
     by the public next operation, after releasing the method target. *)
  Definition next_missing x (err : option E) : effect W Id E :=
    match err with
    | None => missing_iteration next_name x None
    | Some e => λ w out after, out = Raised e /\ after = w
    end.
  Definition python_next_value := probe next_name call next_missing.
  Definition python_next x := chain (python_next_value x) (λ v, succeed (Some v)).

  Lemma next_method_exact x w out after :
    python_next_value x w out after <->
      special_call methods next_name (λ obj, absent_iteration_method protocol next_name obj None)
        [] x w out after.
  Proof.
    rewrite /special_call /python_next_value /probe_method.
    destruct (lookup next_name w x) as [d|] eqn:Hlookup.
    - split.
      + intros (r & mid & Hprep & Hnext). eapply Dispatch.Dispatch; first exact Hlookup.
        exists r, mid. split; first done. by destruct r.
      + intros Hcall. apply (Dispatch.known_slot Hlookup) in Hcall as (r & mid & Hprep & Hnext).
        exists r, mid. split; first done. by destruct r.
    - split.
      + intros (e & -> & Hfail). by apply Dispatch.Missing.
      + intros Hcall. by apply (Dispatch.missing_slot Hlookup) in Hcall.
  Qed.

  Lemma disabled_iteration x w d t first out after :
    lookup iter_name w x = Some d ->
    effect_at (prepare_target methods d x) w (Returned t) first ->
    method_function t = none_value protocol ->
    python_iter x w out after <->
      exists mid, drop t None first mid /\ not_iterable x None mid out after.
  Proof.
    intros Hlookup Hprepare Hnone.
    rewrite /python_iter (probe_at _ _ _ _ _ _ _ _ _ Hlookup Hprepare) /resume_probe /iter_ready.
    by rewrite bool_decide_true.
  Qed.

  Lemma failed_iter_getter x w d e first out after :
    lookup iter_name w x = Some d ->
    effect_at (prepare_target methods d x) w (Raised e) first ->
    python_iter x w out after <->
      exists mid, clear e first mid /\ probe_sequence x mid out after.
  Proof.
    intros Hlookup Hprepare.
    by rewrite /python_iter (probe_at _ _ _ _ _ _ _ _ _ Hlookup Hprepare).
  Qed.

  Lemma failed_async_getter key x w d e first out after :
    lookup key w x = Some d ->
    effect_at (prepare_target methods d x) w (Raised e) first ->
    async_method key x w out after <-> missing_iteration key x (Some e) first out after.
  Proof.
    intros Hlookup Hprepare.
    by rewrite /async_method (probe_at _ _ _ _ _ _ _ _ _ Hlookup Hprepare).
  Qed.

  Lemma failed_next_getter x w d e first :
    lookup next_name w x = Some d ->
    effect_at (prepare_target methods d x) w (Raised e) first ->
    effect_at (python_next x) w (Raised e) first.
  Proof.
    intros Hlookup Hprepare. apply chain_error_at. intros out after.
    by rewrite /python_next_value (probe_at _ _ _ _ _ _ _ _ _ Hlookup Hprepare).
  Qed.

  Context {S : Type}.
  Variable select : iteration_kind -> W -> Id -> option (iteration_handler S).
  Variable native : iteration_kind -> S -> Id -> effect W Id E.

  Definition python_iteration : iteration_protocol W Id (iteration_handler S) E := {|
    iterator_objects := sequence_objects protocol;
    iteration_slot := select;
    call_iterator := λ kind slot, match slot with
      | PythonIteration => python_iterator kind
      | NativeIteration s => native kind s
      end;
    iteration_failure := λ fault, fail_iteration protocol fault None;
    release_iterator := drop_invalid protocol
  |}.
End Methods.

Section Advance.
  Context `{Countable Id} {W Slot S E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : iterator_methods W Id E.
  (* This selector is consulted only under the public iterator check.
     A next implementation is selected afresh for every single step. *)
  Variable select : W -> Id -> iteration_handler S.
  Variable native : S -> Id -> effect W (option Id) E.

  Definition selected_advance x : effect W (option Id) E := λ w,
    match select w x with
    | PythonIteration => python_next methods protocol x w
    | NativeIteration s => native s x w
    end.

  Lemma python_advance x w :
    select w x = PythonIteration ->
    selected_advance x w = python_next methods protocol x w.
  Proof. intros Hslot. by rewrite /selected_advance Hslot. Qed.

  Lemma native_advance x w s :
    select w x = NativeIteration s -> selected_advance x w = native s x w.
  Proof. intros Hslot. by rewrite /selected_advance Hslot. Qed.
End Advance.
