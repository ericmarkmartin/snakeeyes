From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Number
  Integer Methods MethodProbe HashInteger PreparedSlot MethodHash.

(* The descriptor on class 2 binds to a temporary callable. Its target
   must be released before inspecting the return value. The instance
   field is a decoy. The type-initialization branches separately witness
   the single re-read when a C type starts without a hash slot. *)
Inductive hash_case :=
| Callback (n : Z)
| WrongResult
| GetterError
| GetterNone
| CallError
| DirectInteger (n : Z)
| UnreadyInteger (n : Z)
| UnreadyFailure
| Disabled.

Inductive hash_failure :=
| BindingException | MethodException | Unhashable | ConversionOverflow
| ResultTypeError | ReadinessError | Stale.
Inductive hash_event :=
| InitializeType
| Bind
| Invoke
| DropTarget (f : nat) (err : option hash_failure)
| CastError
| ClearCast
| DropAnswer
| RejectAnswer
| FailHash (pending : option hash_failure).

Record hash_world := HashWorld {
  scenario : hash_case;
  initialized : bool;
  history : list hash_event
}.

Definition start mode := HashWorld mode false [].
Definition emit w event := HashWorld (scenario w)
  (match event,scenario w with InitializeType,UnreadyInteger _ => true | _,_ => initialized w end)
  (history w ++ [event]).
Definition plain (cls : nat) k := ObjectRecord cls k ∅ [].
Definition hash_graph : object_heap nat :=
  <[4 := Some (put_attribute (plain 2 Ordinary) hash_name 12)]>
  (<[2 := Some (put_attribute (plain 0 (ClassBases [1])) hash_name 5)]>
  (<[1 := Some (plain 0 (ClassBases []))]>
  (<[0 := Some (plain 0 (ClassBases [1]))]>
    (gset_to_gmap (Some (plain 1 Ordinary)) ({[5;6;7;8;12]} : gset nat))))).

Definition getter_result mode : api_result nat hash_failure :=
  match mode with
  | GetterError => Raised BindingException
  | GetterNone => Returned 8
  | _ => Returned 6
  end.

Definition body_result mode : api_result nat hash_failure :=
  match mode with CallError => Raised MethodException | _ => Returned 7 end.

Definition hash_attrs : attribute_model hash_world nat unit hash_failure := {|
  graph := λ _, hash_graph;
  ancestors := λ _ cls, match cls with 1 => [] | _ => [1] end;
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d x w out after, after = emit w Bind /\
    out = match d, x with 5,4 => getter_result (scenario w) | _,_ => Raised Stale end;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition methods : method_model hash_world nat unit hash_failure := {|
  method_attrs := hash_attrs;
  direct_plan := λ _ _ _, None;
  call_function := λ f args w out after, after = emit w Invoke /\
    out = match f,args with 6,[] => body_result (scenario w) | _,_ => Raised Stale end;
  drop_target := λ t err w after, after = emit w (DropTarget (method_function t) err)
|}.

Definition checks : hash_validation hash_world nat hash_failure := {|
  hash_payload := λ w x, match scenario w,x with
    | Callback n,7 | DirectInteger n,4 | UnreadyInteger n,4 => Some n
    | _,_ => None end;
  cast_failure := λ _ w e after, e = ConversionOverflow /\ after = emit w CastError;
  clear_cast := λ _ w after, after = emit w ClearCast;
  hash_type_error := λ w e after, e = ResultTypeError /\ after = emit w RejectAnswer;
  release_hash := λ _ _ w after, after = emit w DropAnswer
|}.

Definition lookup w (_ : nat) : option (hash_slot unit) :=
  match scenario w with
  | DirectInteger _ => Some BuiltinIntegerHash
  | UnreadyInteger _ => if initialized w then Some BuiltinIntegerHash else None
  | UnreadyFailure => None
  | Disabled => Some DisabledHash
  | _ => Some PythonHash
  end.

Definition example {maximum} (domain : hash_domain maximum) :
    hash_profile hash_world nat unit unit hash_failure maximum := {|
  limits := domain; validation := checks; hash_methods := methods; none_object := 8;
  unhashable := λ _ err w e after, e = Unhashable /\ after = emit w (FailHash err);
  hash_lookup := lookup;
  type_ready := λ w _, match scenario w with
    | UnreadyInteger _ | UnreadyFailure => initialized w | _ => true end;
  prepare_type := λ _ w out after,
    out = match scenario w with UnreadyFailure => Raised ReadinessError | _ => Returned tt end /\
    after = emit w InitializeType;
  native_hash := λ _ _ _ _ _, False
|}.

Definition bound mode := emit (start mode) Bind.
Definition called mode := emit (bound mode) Invoke.
Definition dropped mode := emit (called mode) (DropTarget 6 (pending (body_result mode))).

Lemma instance_decoy w :
  field_at hash_graph 4 hash_name = Some 12 /\
  find_special hash_attrs hash_name w 4 = Some 5.
Proof. by split. Qed.

Lemma bound_target mode f :
  getter_result mode = Returned f ->
  effect_at (prepare_target methods 5 4) (start mode)
    (Returned (Target f None)) (bound mode).
Proof.
  intros Hget.
  change (effect_at (chain (descriptor_value hash_attrs 5 4) (λ f, succeed (Target f None)))
    (start mode) (Returned (Target f None)) (bound mode)).
  apply (chain_success_at _ _ f _ (bound mode)).
  - intros out after. change (after = bound mode /\ out = getter_result mode <->
      out = Returned f /\ after = bound mode). rewrite Hget. tauto.
  - by intros.
Qed.

Section Hashing.
  Context {maximum : Z}.
  Variable domain : hash_domain maximum.
  Local Notation profile := (example domain).
  Local Notation run := (hash_call profile 4).

  Lemma invoked mode :
    getter_result mode = Returned 6 ->
    effect_at (probe_hash profile 4) (start mode) (body_result mode) (dropped mode).
  Proof.
    intros Hget. apply (called_target profile 4 5 (Target 6 None) _ (bound mode)
      _ (called mode)); [done|by apply bound_target|done| |by intros].
    intros out after. change (after = called mode /\ out = body_result mode <->
      out = body_result mode /\ after = called mode). tauto.
  Qed.

  Lemma failed_binding :
    effect_at run (start GetterError) (Raised Unhashable)
      (emit (bound GetterError) (FailHash (Some BindingException))).
  Proof.
    intros out after. rewrite (python_slot profile 4 (start GetterError) out after ltac:(done)).
    apply chain_error_at. intros answer mid.
    rewrite (failed_getter profile 4 (start GetterError) 5 BindingException (bound GetterError) ltac:(done)).
    - change (effect_at (chain (descriptor_value hash_attrs 5 4) (λ f, succeed (Target f None)))
        (start GetterError) (Raised BindingException) (bound GetterError)).
      apply chain_error_at.
      intros r last. change (last = bound GetterError /\ r = Raised BindingException <->
        r = Raised BindingException /\ last = bound GetterError). tauto.
    - split.
      + intros (e & -> & -> & ->). done.
      + intros [-> ->]. by exists Unhashable.
  Qed.

  Lemma disabled_by_getter :
    effect_at run (start GetterNone) (Raised Unhashable)
      (emit (emit (bound GetterNone) (DropTarget 8 None)) (FailHash None)).
  Proof.
    intros out after. rewrite (python_slot profile 4 (start GetterNone) out after ltac:(done)).
    apply chain_error_at. intros answer mid.
    rewrite /probe_hash
      (probe_at (hash_methods profile) hash_name (hash_target profile) (unavailable profile)
        4 (start GetterNone) 5 (Returned (Target 8 None)) (bound GetterNone)
        ltac:(done) (bound_target GetterNone 8 ltac:(done))).
    cbn [resume_probe]. rewrite (none_target profile 4 (Target 8 None) _ _ _ ltac:(done)).
    split.
    - intros (last & -> & e & -> & -> & ->). done.
    - intros [-> ->]. exists (emit (bound GetterNone) (DropTarget 8 None)).
      split; first done. by exists Unhashable.
  Qed.

  Lemma method_error :
    effect_at run (start CallError) (Raised MethodException) (dropped CallError).
  Proof.
    intros out after. rewrite (python_slot profile 4 (start CallError) out after ltac:(done)).
    apply chain_error_at. by apply (invoked CallError).
  Qed.

  Lemma invalid_result :
    effect_at run (start WrongResult) (Raised ResultTypeError)
      (emit (emit (dropped WrongResult) DropAnswer) RejectAnswer).
  Proof.
    intros out after. rewrite (python_slot profile 4 (start WrongResult) out after ltac:(done))
      /python_hash (chain_at _ _ 7 _ _ (invoked WrongResult ltac:(done))).
    rewrite (finish_invalid domain checks 7 (dropped WrongResult) _ _ ltac:(done)).
    split.
    - intros (e & mid & -> & -> & -> & ->). done.
    - intros [-> ->]. by exists ResultTypeError, (emit (dropped WrongResult) DropAnswer).
  Qed.

  Definition integer_world n :=
    let mid := dropped (Callback n) in
    match as_ssize maximum (Some n) with
    | Returned _ => emit mid DropAnswer
    | Raised _ => emit (emit (emit mid CastError) ClearCast) DropAnswer
    end.

  Lemma callback_integer n :
    effect_at run (start (Callback n)) (Returned (callback_hash domain n)) (integer_world n).
  Proof.
    intros out after. rewrite (python_slot profile 4 (start (Callback n)) out after ltac:(done))
      /python_hash (chain_at _ _ 7 _ _ (invoked (Callback n) ltac:(done))).
    assert (Hpayload : hash_payload checks (dropped (Callback n)) 7 = Some n) by done.
    destruct (decide ((-(maximum + 1) <= n <= maximum)%Z)) as [Hfits|Hoverflow].
    - rewrite (finish_fits domain checks _ _ _ _ _ Hpayload Hfits).
      destruct (as_ssize_fits _ _ Hfits) as (size & Hsize & _).
      by rewrite /integer_world Hsize.
    - rewrite (finish_overflow domain checks _ _ _ _ _ Hpayload Hoverflow)
        /integer_world /callback_hash (as_ssize_overflow _ _ Hoverflow).
      split.
      + intros [-> (e & mid & cleared & [-> ->] & -> & _ & ->)]. done.
      + intros [-> ->]. split; first done. exists ConversionOverflow,
          (emit (dropped (Callback n)) CastError),
          (emit (emit (dropped (Callback n)) CastError) ClearCast). done.
  Qed.

  Lemma prepare_integer n :
    effect_at run (start (UnreadyInteger n)) (Returned (integer_hash domain n))
      (emit (start (UnreadyInteger n)) InitializeType).
  Proof.
    intros out after.
    rewrite /hash_call /resolve_hash /invoke_hash.
    change (prepared_call (hash_lookup profile) (type_ready profile) (prepare_type profile)
      (disabled profile) (hash_handler profile) 4 (start (UnreadyInteger n)) out after <->
      out = Returned (integer_hash domain n) /\ after = emit (start (UnreadyInteger n)) InitializeType).
    rewrite (prepared_installs (hash_lookup profile) (type_ready profile) (prepare_type profile)
      (disabled profile) (hash_handler profile) 4 (start (UnreadyInteger n))
      (emit (start (UnreadyInteger n)) InitializeType) BuiltinIntegerHash out after
      ltac:(done) ltac:(done) ltac:(by intros) ltac:(done)).
    split.
    - intros (k & Hk & -> & ->). change (Some n = Some k) in Hk. by injection Hk as ->.
    - intros [-> ->]. by exists n.
  Qed.

  Lemma failed_initialization :
    effect_at run (start UnreadyFailure) (Raised ReadinessError)
      (emit (start UnreadyFailure) InitializeType).
  Proof.
    apply (prepared_fails (hash_lookup profile) (type_ready profile) (prepare_type profile)
      (disabled profile) (hash_handler profile)); [done|done|by intros].
  Qed.

  Lemma disabled_type :
    effect_at run (start Disabled) (Raised Unhashable) (emit (start Disabled) (FailHash None)).
  Proof.
    intros out after. rewrite (disabled_slot profile 4 (start Disabled) out after ltac:(done)).
    split; [by intros (e & -> & -> & ->)|intros [-> ->]; by exists Unhashable].
  Qed.

  Definition final_result mode : api_result (hash_value maximum) hash_failure :=
    match mode with
    | Callback n => Returned (callback_hash domain n)
    | WrongResult => Raised ResultTypeError
    | GetterError | GetterNone | Disabled => Raised Unhashable
    | CallError => Raised MethodException
    | DirectInteger n | UnreadyInteger n => Returned (integer_hash domain n)
    | UnreadyFailure => Raised ReadinessError
    end.

  Definition final_world mode :=
    match mode with
    | Callback n => integer_world n
    | WrongResult => emit (emit (dropped WrongResult) DropAnswer) RejectAnswer
    | GetterError => emit (bound GetterError) (FailHash (Some BindingException))
    | GetterNone => emit (emit (bound GetterNone) (DropTarget 8 None)) (FailHash None)
    | CallError => dropped CallError
    | DirectInteger _ => start mode
    | UnreadyInteger _ | UnreadyFailure => emit (start mode) InitializeType
    | Disabled => emit (start Disabled) (FailHash None)
    end.

  Lemma hash_example mode : effect_at run (start mode) (final_result mode) (final_world mode).
  Proof.
    destruct mode.
    - apply callback_integer.
    - apply invalid_result.
    - apply failed_binding.
    - apply disabled_by_getter.
    - apply method_error.
    - apply (integer_slot profile 4 (start (DirectInteger n)) n); done.
    - apply prepare_integer.
    - apply failed_initialization.
    - apply disabled_type.
  Qed.
End Hashing.
