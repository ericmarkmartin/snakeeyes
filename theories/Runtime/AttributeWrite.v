From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Methods
  MethodArithmetic MethodChange Mutation.

Inductive change_receiver := AttributeReceiver | DescriptorReceiver.

Definition setter_name receiver : list Z :=
  match receiver with
  | AttributeReceiver => [95;95;115;101;116;97;116;116;114;95;95]
  | DescriptorReceiver => [95;95;115;101;116;95;95]
  end%Z.

Definition deleter_name receiver : list Z :=
  match receiver with
  | AttributeReceiver => [95;95;100;101;108;97;116;116;114;95;95]
  | DescriptorReceiver => [95;95;100;101;108;101;116;101;95;95]
  end%Z.

Inductive attribute_writer := PythonWriter | InstanceWriter | OtherWriter.

Record write_protocol (W Id Slot E : Type) `{Countable Id} := WriteProtocol {
  writer_methods : method_model W Id Slot E;
  missing_writer : list Z -> Id -> effect W Id E;
  release_write : Id -> option E -> W -> W -> Prop;
  python_setter : Slot -> bool;
  exact_name : Id -> option (list Z);
  acquire_name : Id -> W -> Id -> W -> Prop;
  writer_at : W -> Id -> attribute_writer;
  other_writer : Id -> Id -> option Id -> effect W unit E
}.
Arguments write_protocol _ _ _ _ {_ _}.
Arguments writer_methods {W Id Slot E _ _} _.
Arguments missing_writer {W Id Slot E _ _} _.
Arguments release_write {W Id Slot E _ _} _.
Arguments python_setter {W Id Slot E _ _} _.
Arguments exact_name {W Id Slot E _ _} _.
Arguments acquire_name {W Id Slot E _ _} _.
Arguments writer_at {W Id Slot E _ _} _.
Arguments other_writer {W Id Slot E _ _} _.

Section Writes.
  Context `{Countable Id} {W Slot E : Type}.
  Variable model : write_protocol W Id Slot E.
  Local Notation methods := (writer_methods model).
  Local Notation attrs := (method_attrs methods).
  Local Notation drop := (release_write model).

  Definition writer_method key :=
    invoke_or methods key (missing_writer model key).

  Definition python_change receiver :=
    change_status (writer_method (setter_name receiver))
      (writer_method (deleter_name receiver)) drop.

  (* The generic setter retains the raw data descriptor for the entire
     setter invocation. The temporary method result is dropped first. *)
  Definition descriptor_change s d x value :=
    if python_setter model s then cleanup drop d
      (python_change DescriptorReceiver value d x)
    else invoke_set attrs s d x value.

  Definition with_setters : attribute_model W Id Slot E := {|
    graph := graph attrs;
    ancestors := ancestors attrs;
    descriptor := descriptor attrs;
    plain_name := plain_name attrs;
    invoke_get := invoke_get attrs;
    invoke_set := descriptor_change;
    no_field := no_field attrs;
    change_field := change_field attrs;
    drop_replaced := drop_replaced attrs;
    general_read := general_read attrs;
    general_write := general_write attrs
  |}.

  Lemma selected_descriptor x name value w key d s out after :
    plain_name attrs w x name = Some key ->
    write_route_at attrs w x key = CallSetter d s -> python_setter model s = true ->
    generic_set with_setters x name value w out after <->
      cleanup drop d (python_change DescriptorReceiver value d x) w out after.
  Proof.
    intros Hname Hroute Hpython.
    change (plain_name with_setters w x name = Some key) in Hname.
    change (write_route_at with_setters w x key = CallSetter d s) in Hroute.
    rewrite /generic_set Hname Hroute /with_setters /= /descriptor_change Hpython. done.
  Qed.

  (* Returning a descriptor identity here means its slot uses Python
     methods. Other setters can keep their own resource protocols. *)
  Definition selected_writer x name w :=
    match plain_name attrs w x name with
    | None => None
    | Some key => match write_route_at attrs w x key with
      | CallSetter d s => if python_setter model s then Some d else None
      | StoreField => None
      end
    end.

  Lemma selected_writer_route x name w d :
    selected_writer x name w = Some d ->
    exists key s, plain_name attrs w x name = Some key /\
      write_route_at attrs w x key = CallSetter d s /\ python_setter model s = true.
  Proof.
    rewrite /selected_writer. destruct (plain_name attrs w x name) as [key|]; last discriminate.
    destruct (write_route_at attrs w x key) as [|obj s] eqn:Hroute; first discriminate.
    destruct (python_setter model s) eqn:Hpython; last discriminate.
    intros [= ->]. by exists key, s.
  Qed.

  Lemma other_setter x name value w :
    selected_writer x name w = None ->
    generic_set with_setters x name value w = generic_set attrs x name value w.
  Proof.
    rewrite /selected_writer /generic_set.
    replace (plain_name with_setters w x name) with (plain_name attrs w x name) by done.
    destruct (plain_name attrs w x name) as [key|]; last done.
    replace (write_route_at with_setters w x key) with (write_route_at attrs w x key) by done.
    destruct (write_route_at attrs w x key) as [|obj s]; first done.
    change (invoke_set with_setters s obj x value w) with (descriptor_change s obj x value w).
    rewrite /descriptor_change. destruct (python_setter model s); [discriminate|done].
  Qed.

  (* Interning an exact string may return an equal preexisting string.
     No such change of identity is permitted for a Unicode subclass. *)
  Definition same_name original name := original = name \/ exists text,
    exact_name model original = Some text /\ exact_name model name = Some text.

  Definition intern_argument original w name mid :=
    same_name original name /\ acquire_name model original w name mid.

  Lemma preserve_subclass original w name mid :
    exact_name model original = None ->
    intern_argument original w name mid -> name = original.
  Proof.
    intros Hnonexact [[->|(text & Hexact & _)] _]; congruence.
  Qed.

  Definition write_path route (a : Id * option Id) name :=
    match route with
    | PythonWriter => python_change AttributeReceiver a.2 a.1 name
    | InstanceWriter => generic_set with_setters a.1 name a.2
    | OtherWriter => other_writer model a.1 name a.2
    end.

  Definition write_choice (a : Id * option Id) (_ : Id) w := writer_at model w a.1.
  Definition write_interned a name : effect W unit E :=
    λ w, write_path (write_choice a name w) a name w.

  Definition attribute_write x original value : effect W unit E :=
    λ w out after, exists name mid, intern_argument original w name mid /\
      cleanup drop name (write_interned (x,value) name) mid out after.

  Lemma write_at x original value w name mid out after :
    (forall n next, intern_argument original w n next <-> n = name /\ next = mid) ->
    attribute_write x original value w out after <->
      cleanup drop name (write_interned (x,value) name) mid out after.
  Proof.
    intros Hname. split.
    - intros (n & first & Hget & Hrest). by apply Hname in Hget as [-> ->].
    - intros Hrest. exists name, mid. split; last done. by apply Hname.
  Qed.

  Variable base : write_model W Id E.

  (* Implement an available attribute slot. Missing-slot errors and
     non-attribute operations retain the original write model. *)
  Definition with_attribute_writes : write_model W Id E := {|
    is_unicode := is_unicode base;
    is_dictionary := is_dictionary base;
    write_slots := write_slots base;
    write_effect := λ route, match route with
      | AttributeSlot => attribute_write
      | _ => write_effect base route
      end
  |}.

  Lemma attribute_write_exact x original value w out after :
    write_slots base w x SetAttribute = true ->
    write_call with_attribute_writes AttrWrite x original value w out after <->
      attribute_write x original value w out after.
  Proof.
    intros Hhas. rewrite /write_call /with_attribute_writes /= Hhas /=.
    split; first by intros [Hstep _]. intros Hstep. split; first done.
    destruct out; [discriminate|done].
  Qed.

  Lemma absent_writer_exact x original value w out after :
    write_slots base w x SetAttribute = false ->
    write_call with_attribute_writes AttrWrite x original value w out after <->
      write_call base AttrWrite x original value w out after.
  Proof. intros Hnone. by rewrite /write_call /with_attribute_writes /= Hnone. Qed.
End Writes.
