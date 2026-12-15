From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result.

(* This projection of an object graph describes plain name lookup. The
   name is a sequence of code points. The binding supplies the suffix of
   the effective MRO after the class itself, including any metaclass
   customization. Computing a new MRO is a separate operation. *)
Section ClassLookup.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x y : Id) (key : list Z).

  Definition field_at h x key :=
    match h !! x with
    | Some (Some d) => attributes d !! key
    | _ => None
    end.

  Fixpoint first_field h (classes : list Id) key :=
    match classes with
    | [] => None
    | c :: rest =>
        match field_at h c key with
        | Some y => Some y
        | None => first_field h rest key
        end
    end.

  (* Implicit special methods bypass the instance's own attributes.
     The selected object can still require descriptor binding. *)
  Definition class_field h (ancestors : Id -> list Id) x key :=
    match h !! x with
    | Some (Some d) => first_field h (class_id d :: ancestors (class_id d)) key
    | _ => None
    end.

  Lemma field_at_live h x key y :
    heap_closed h -> field_at h x key = Some y -> live h y.
  Proof.
    intros Hh. rewrite /field_at. destruct (h !! x) as [[d|]|] eqn:Hx; try discriminate.
    intros Hkey. eapply attribute_live; eassumption.
  Qed.

  Lemma first_field_live h classes key y :
    heap_closed h -> first_field h classes key = Some y -> live h y.
  Proof.
    intros Hh. induction classes as [|c rest IH]; first discriminate.
    simpl. destruct (field_at h c key) eqn:Hc; last exact IH.
    intros [= <-]. eapply field_at_live; eassumption.
  Qed.

  Lemma class_field_live h ancestors x key y :
    heap_closed h -> class_field h ancestors x key = Some y -> live h y.
  Proof.
    intros Hh. rewrite /class_field. destruct (h !! x) as [[d|]|]; try discriminate.
    apply first_field_live; assumption.
  Qed.

  Lemma class_field_here h ancestors x d c key y :
    object_at h x d -> object_at h (class_id d) c -> attributes c !! key = Some y ->
    class_field h ancestors x key = Some y.
  Proof. rewrite /object_at /class_field. intros -> Hc Hkey. simpl. by rewrite /field_at Hc Hkey. Qed.

  Lemma class_field_inherited h ancestors x d c key :
    object_at h x d -> object_at h (class_id d) c -> attributes c !! key = None ->
    class_field h ancestors x key = first_field h (ancestors (class_id d)) key.
  Proof. rewrite /object_at /class_field. intros -> Hc Hkey. simpl. by rewrite /field_at Hc Hkey. Qed.
End ClassLookup.

Record descriptor_slots (Slot : Type) := DescriptorSlots {
  getter : option Slot;
  setter : option Slot
}.
Arguments DescriptorSlots {Slot} _ _.
Arguments getter {Slot} _.
Arguments setter {Slot} _.

Inductive read_route (Id Slot : Type) :=
| ReadValue (obj : Id)
| CallGetter (descriptor : Id) (get : Slot)
| MissingAttribute.
Arguments ReadValue {Id Slot} _.
Arguments CallGetter {Id Slot} _ _.
Arguments MissingAttribute {Id Slot}.

Inductive write_route (Id Slot : Type) :=
| StoreField
| CallSetter (descriptor : Id) (set : Slot).
Arguments StoreField {Id Slot}.
Arguments CallSetter {Id Slot} _ _.

Section Selection.
  Context {Id Slot : Type}.
  Variable slots : Id -> descriptor_slots Slot.

  (* A setter alone makes a data descriptor, but it needs a getter
     to take precedence over an instance value on a read. *)
  Definition select_read (class instance : option Id) : read_route Id Slot :=
    match class with
    | Some d =>
        match getter (slots d), setter (slots d), instance with
        | Some g, Some _, _ => CallGetter d g
        | _, _, Some y => ReadValue y
        | Some g, None, None => CallGetter d g
        | None, _, None => ReadValue d
        end
    | None => match instance with Some y => ReadValue y | None => MissingAttribute end
    end.

  Definition select_write (class : option Id) : write_route Id Slot :=
    match class with
    | Some d => match setter (slots d) with
                | Some f => CallSetter d f
                | None => StoreField
                end
    | None => StoreField
    end.

  Lemma data_getter_first d g f instance :
    getter (slots d) = Some g -> setter (slots d) = Some f ->
    select_read (Some d) instance = CallGetter d g.
  Proof. rewrite /select_read. by intros -> ->. Qed.

  Lemma instance_shadows d y :
    getter (slots d) = None \/ setter (slots d) = None ->
    select_read (Some d) (Some y) = ReadValue y.
  Proof. rewrite /select_read. intros [-> | ->]; destruct (getter (slots d)); done. Qed.

  Lemma setter_first d f :
    setter (slots d) = Some f -> select_write (Some d) = CallSetter d f.
  Proof. rewrite /select_write. by intros ->. Qed.

  Definition read_target (route : read_route Id Slot) :=
    match route with
    | ReadValue y | CallGetter y _ => Some y
    | MissingAttribute => None
    end.

  Lemma read_target_source class instance y :
    read_target (select_read class instance) = Some y ->
    class = Some y \/ instance = Some y.
  Proof.
    destruct class as [d|], instance; rewrite /select_read;
      try destruct (getter (slots d)); try destruct (setter (slots d)); simpl; auto.
  Qed.
End Selection.

Section Targets.
  Context `{Countable Id} {Slot : Type}.
  Variable h : object_heap Id.
  Variable ancestors : Id -> list Id.
  Variable slots : Id -> descriptor_slots Slot.

  Definition read_field x key :=
    select_read slots (class_field h ancestors x key) (field_at h x key).
  Definition write_field x key := select_write slots (class_field h ancestors x key).

  Lemma read_target_live x key y :
    heap_closed h -> read_target (read_field x key) = Some y -> live h y.
  Proof.
    intros Hh Ht. apply read_target_source in Ht as [Hc|Hi].
    - eapply class_field_live; eassumption.
    - eapply field_at_live; eassumption.
  Qed.

  Lemma setter_live x key d f :
    heap_closed h -> write_field x key = CallSetter d f -> live h d.
  Proof.
    intros Hh. rewrite /write_field /select_write.
    destruct (class_field h ancestors x key) as [y|] eqn:Hc; last discriminate.
    destruct (setter (slots y)); last discriminate.
    intros [= <- _]. eapply class_field_live; eassumption.
  Qed.
End Targets.

(* A model can justify fast, exact dispatch for an individual object
   and key. A successful projection means the type is ready, name and
   dictionary probes are pure, and storage changes are visible before a
   replaced value is released. Subclass hashing, equality, lazy allocation
   or other re-entrant work can instead use the general path. *)
Record attribute_model (W Id Slot E : Type) `{Countable Id} := {
  graph : W -> object_heap Id;
  ancestors : W -> Id -> list Id;
  descriptor : W -> Id -> descriptor_slots Slot;
  plain_name : W -> Id -> Id -> option (list Z);
  (* The descriptor is held for the call. Effects include dropping it. *)
  invoke_get : Slot -> Id -> Id -> W -> api_result Id E -> W -> Prop;
  invoke_set : Slot -> Id -> Id -> option Id -> W -> api_result unit E -> W -> Prop;
  no_field : Id -> Id -> W -> E -> W -> Prop;
  change_field : Id -> list Z -> option Id -> W -> api_result unit E -> W -> Prop;
  drop_replaced : Id -> W -> W -> Prop;
  general_read : Id -> Id -> W -> api_result Id E -> W -> Prop;
  general_write : Id -> Id -> option Id -> W -> api_result unit E -> W -> Prop
}.
Arguments attribute_model _ _ _ _ {_ _}.
Arguments graph {W Id Slot E _ _} _.
Arguments ancestors {W Id Slot E _ _} _.
Arguments descriptor {W Id Slot E _ _} _.
Arguments plain_name {W Id Slot E _ _} _.
Arguments invoke_get {W Id Slot E _ _} _.
Arguments invoke_set {W Id Slot E _ _} _.
Arguments no_field {W Id Slot E _ _} _.
Arguments change_field {W Id Slot E _ _} _.
Arguments drop_replaced {W Id Slot E _ _} _.
Arguments general_read {W Id Slot E _ _} _.
Arguments general_write {W Id Slot E _ _} _.

Section Access.
  Context {W Slot E : Type} `{Countable Id}.
  Variable model : attribute_model W Id Slot E.

  Definition read_route_at w x key :=
    read_field (graph model w) (ancestors model w) (descriptor model w) x key.
  Definition write_route_at w x key :=
    write_field (graph model w) (ancestors model w) (descriptor model w) x key.

  Definition generic_get x name w out after :=
    match plain_name model w x name with
    | None => general_read model x name w out after
    | Some key =>
        match read_route_at w x key with
        | ReadValue y => out = Returned y /\ after = w
        | CallGetter d g => invoke_get model g d x w out after
        | MissingAttribute => exists e, out = Raised e /\ no_field model x name w e after
        end
    end.

  (* Failure can include allocation errors or an absent storage slot.
     Deletion passes None. Even on success the displaced object can
     mutate the field again during finalization. *)
  Definition store_field x key value w (out : api_result unit E) after :=
    match out with
    | Raised e => change_field model x key value w (Raised e) after
    | Returned _ =>
        exists mid, change_field model x key value w (Returned tt) mid /\
          field_at (graph model mid) x key = value /\
          match field_at (graph model w) x key with
          | None => value <> None /\ after = mid
          | Some y => drop_replaced model y mid after
          end
    end.

  Definition generic_set x name value w out after :=
    match plain_name model w x name with
    | None => general_write model x name value w out after
    | Some key =>
        match write_route_at w x key with
        | CallSetter d f => invoke_set model f d x value w out after
        | StoreField => store_field x key value w out after
        end
    end.

  Lemma stored_new x key y w after :
    field_at (graph model w) x key = None ->
    store_field x key (Some y) w (Returned tt) after ->
    field_at (graph model after) x key = Some y.
  Proof.
    intros Hempty (mid & _ & Hfield & Hdrop). rewrite Hempty in Hdrop.
    destruct Hdrop as [_ ->]. assumption.
  Qed.

  Lemma write_read_new x name key y w mid out after :
    plain_name model w x name = Some key -> write_route_at w x key = StoreField ->
    field_at (graph model w) x key = None ->
    generic_set x name (Some y) w (Returned tt) mid ->
    plain_name model mid x name = Some key ->
    class_field (graph model mid) (ancestors model mid) x key = None ->
    generic_get x name mid out after -> out = Returned y /\ after = mid.
  Proof.
    intros Hname Hwrite Hempty Hset Hname' Hclass.
    rewrite /generic_set Hname Hwrite in Hset.
    have Hfield := stored_new _ _ _ _ _ Hempty Hset.
    by rewrite /generic_get Hname' /read_route_at /read_field Hclass Hfield.
  Qed.
End Access.

(* An instance dictionary may be absent or still need materialization.
   Obtaining the writable dictionary slot can fail before validation of
   the proposed replacement. The old dictionary is released after commit. *)
Record dictionary_model (W Id E : Type) := {
  (* Direct dictionary replacement must be valid for this layout.
     Having a readable dictionary alone does not establish that. *)
  replace_allowed : W -> Id -> Prop;
  instance_dict : W -> Id -> option Id;
  is_dict : W -> Id -> Prop;
  ensure_dict : Id -> W -> api_result Id E -> W -> Prop;
  prepare_slot : Id -> W -> api_result unit E -> W -> Prop;
  invalid_dictionary : Id -> option Id -> W -> E -> W -> Prop;
  install_dict : Id -> Id -> W -> W -> Prop;
  drop_dict : Id -> W -> W -> Prop
}.
Arguments replace_allowed {W Id E} _.
Arguments instance_dict {W Id E} _.
Arguments is_dict {W Id E} _.
Arguments ensure_dict {W Id E} _.
Arguments prepare_slot {W Id E} _.
Arguments invalid_dictionary {W Id E} _.
Arguments install_dict {W Id E} _.
Arguments drop_dict {W Id E} _.

Section Dictionary.
  Context {W Id E : Type}.
  Variable model : dictionary_model W Id E.

  Definition generic_get_dict x w out after :=
    ensure_dict model x w out after /\
    match out with
    | Returned d => instance_dict model after x = Some d /\ is_dict model after d
    | Raised _ => True
    end.

  Inductive generic_set_dict (x : Id) (value : option Id) (w : W) : api_result unit E -> W -> Prop :=
  | NoDictSlot e after : prepare_slot model x w (Raised e) after ->
      generic_set_dict x value w (Raised e) after
  | InvalidDict ready e after : prepare_slot model x w (Returned tt) ready ->
      (forall y, value = Some y -> ~ is_dict model ready y) ->
      invalid_dictionary model x value ready e after ->
      generic_set_dict x value w (Raised e) after
  | SetDict ready d mid after : prepare_slot model x w (Returned tt) ready ->
      value = Some d -> is_dict model ready d ->
      install_dict model x d ready mid -> instance_dict model mid x = Some d ->
      (match instance_dict model ready x with
       | None => after = mid
       | Some old => drop_dict model old mid after
       end) ->
      generic_set_dict x value w (Returned tt) after.

  Lemma cannot_delete_dict x w out after :
    generic_set_dict x None w out after -> exists e, out = Raised e.
  Proof. intros H. inversion H; subst; eauto; discriminate. Qed.
End Dictionary.
