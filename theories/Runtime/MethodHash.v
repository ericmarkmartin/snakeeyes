From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dispatch Number
  Methods MethodProbe HashInteger PreparedSlot.
Require SnakeEyes.Runtime.Metadata.

Definition hash_name := Metadata.ascii "__hash__"%string.

Inductive hash_slot (S : Type) :=
| PythonHash | BuiltinIntegerHash | DisabledHash | NativeHash (native : S).
Arguments PythonHash {S}.
Arguments BuiltinIntegerHash {S}.
Arguments DisabledHash {S}.
Arguments NativeHash {S} _.

Record hash_profile (W Id Slot S E : Type) (maximum : Z) `{Countable Id} := {
  limits : hash_domain maximum;
  validation : hash_validation W Id E;
  hash_methods : method_model W Id Slot E;
  none_object : Id;
  unhashable : Id -> option E -> W -> E -> W -> Prop;
  hash_lookup : W -> Id -> option (hash_slot S);
  type_ready : W -> Id -> bool;
  prepare_type : Id -> effect W unit E;
  native_hash : S -> Id -> effect W (hash_value maximum) E
}.
Arguments hash_profile _ _ _ _ _ _ {_ _}.
Arguments limits {W Id Slot S E maximum _ _} _.
Arguments validation {W Id Slot S E maximum _ _} _.
Arguments hash_methods {W Id Slot S E maximum _ _} _.
Arguments none_object {W Id Slot S E maximum _ _} _.
Arguments unhashable {W Id Slot S E maximum _ _} _.
Arguments hash_lookup {W Id Slot S E maximum _ _} _.
Arguments type_ready {W Id Slot S E maximum _ _} _.
Arguments prepare_type {W Id Slot S E maximum _ _} _.
Arguments native_hash {W Id Slot S E maximum _ _} _.

Section Hashing.
  Context {W Slot S E : Type} {maximum : Z} `{Countable Id}.
  Variable profile : hash_profile W Id Slot S E maximum.
  Local Notation domain := (limits profile).
  Local Notation model := (validation profile).
  Local Notation m := (hash_methods profile).
  Local Notation result := (api_result (hash_value maximum) E).

  Definition disabled x := unhashable profile x None.

  (* A getter error reaches HashNotImplemented with an error already
     pending. The runtime supplies the exception replacement effect.
     An error from the method body itself propagates directly. *)
  Definition unavailable x err : effect W Id E := reject (unhashable profile x err).

  Definition hash_target x (t : method_target Id) :=
    if bool_decide (method_function t = none_object profile) then
      drop_then m (λ y, unavailable y None) x t
    else invoke_empty m x t.

  Definition probe_hash := probe_method m hash_name hash_target unavailable.
  Definition python_hash x := chain (probe_hash x) (finish_hash domain model).

  Definition builtin_hash x w (out : result) after :=
    exists n, hash_payload model w x = Some n /\
      out = Returned (integer_hash domain n) /\ after = w.

  Definition hash_handler (slot : hash_slot S) x : effect W (hash_value maximum) E :=
    match slot with
    | PythonHash => python_hash x
    | BuiltinIntegerHash => builtin_hash x
    | DisabledHash => reject (disabled x)
    | NativeHash s => native_hash profile s x
    end.

  Definition resolve_hash := resolve (hash_lookup profile) (type_ready profile).
  Definition invoke_hash :=
    prepared_handler (hash_lookup profile) (prepare_type profile) disabled hash_handler.
  Definition hash_call := slot_call resolve_hash disabled invoke_hash.

  Lemma python_slot x w out after :
    hash_lookup profile w x = Some PythonHash ->
    hash_call x w out after <-> python_hash x w out after.
  Proof.
    intros Hslot. exact (prepared_existing (hash_lookup profile) (type_ready profile)
      (prepare_type profile) disabled hash_handler x w PythonHash out after Hslot).
  Qed.

  Lemma disabled_slot x w out after :
    hash_lookup profile w x = Some DisabledHash ->
    hash_call x w out after <-> reject (disabled x) w out after.
  Proof.
    intros Hslot. exact (prepared_existing (hash_lookup profile) (type_ready profile)
      (prepare_type profile) disabled hash_handler x w DisabledHash out after Hslot).
  Qed.

  Lemma integer_slot x w n :
    hash_lookup profile w x = Some BuiltinIntegerHash -> hash_payload model w x = Some n ->
    effect_at (hash_call x) w (Returned (integer_hash domain n)) w.
  Proof.
    intros Hslot Hn out after. unfold hash_call, resolve_hash, invoke_hash.
    change (prepared_call (hash_lookup profile) (type_ready profile) (prepare_type profile)
      disabled hash_handler x w out after <-> out = Returned (integer_hash domain n) /\ after = w).
    rewrite (prepared_existing _ _ _ _ _ _ _ _ out after Hslot). split.
    - intros (k & Hk & -> & ->). assert (n=k) by congruence. by subst k.
    - intros [-> ->]. by exists n.
  Qed.

  Lemma failed_getter x w d e mid :
    find_special (method_attrs m) hash_name w x = Some d ->
    effect_at (prepare_target m d x) w (Raised e) mid ->
    forall out after, probe_hash x w out after <-> unavailable x (Some e) mid out after.
  Proof.
    intros Hread Hget. apply (probe_at m hash_name hash_target unavailable x w d
      (Raised e) mid Hread Hget).
  Qed.

  Lemma none_target x t w out after :
    method_function t = none_object profile ->
    hash_target x t w out after <->
    exists mid, drop_target m t None w mid /\ unavailable x None mid out after.
  Proof. intros Heq. rewrite /hash_target. by case_bool_decide. Qed.

  Lemma called_target x d t w first value mid after :
    find_special (method_attrs m) hash_name w x = Some d ->
    effect_at (prepare_target m d x) w (Returned t) first ->
    method_function t <> none_object profile ->
    effect_at (invoke_target m [] t) first value mid ->
    (forall z, drop_target m t (pending value) mid z <-> z = after) ->
    effect_at (probe_hash x) w value after.
  Proof.
    intros Hlookup Hget Hcallable Hcall Hdrop out last. rewrite /probe_hash
      (probe_at m hash_name hash_target unavailable x w d (Returned t) first Hlookup Hget).
    cbn [resume_probe]. rewrite /hash_target. case_bool_decide; first contradiction.
    apply (cleanup_at _ _ _ _ _ mid); done.
  Qed.

  Lemma python_answer x w h after :
    python_hash x w (Returned h) after ->
    exists obj mid n last, probe_hash x w (Returned obj) mid /\
      hash_payload model mid obj = Some n /\ h = callback_hash domain n /\
      cast_hash domain model obj n mid (Returned h) last /\
      release_hash model obj None last after.
  Proof.
    rewrite /python_hash chain_returned. intros (obj & mid & Hprobe & Hfinish).
    destruct (hash_payload model mid obj) as [n|] eqn:Hpayload.
    - destruct (finish_integer domain model obj n mid _ after Hpayload Hfinish) as [Heq (last & Hcast & Hdrop)].
      injection Heq as Hhash. by exists obj,mid,n,last.
    - destruct (proj1 (finish_invalid domain model obj mid _ after Hpayload) Hfinish) as (e & last & _ & Hbad & _).
      discriminate.
  Qed.
End Hashing.
