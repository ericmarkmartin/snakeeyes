From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Calls Names Attributes
  MethodDef CFunctions DescriptorDefs.

Record descriptor (O Fn C : Type) := Descriptor {
  owner : O;
  interned_name : O;
  body : declaration Fn C
}.
Arguments Descriptor {O Fn C} _ _ _.
Arguments owner {O Fn C} _.
Arguments interned_name {O Fn C} _.
Arguments body {O Fn C} _.

Inductive descriptor_error :=
| InvalidFlags | RelativeMember | NeedsType | WrongSubtype | WrongInstance
| MissingReader | MissingWriter.

(* A wrapper descriptor, such as int.__add__, is a different kind of
   object from the descriptors constructed from C method definitions. *)
Record descriptor_model (W O Fn C E : Type) := DescriptorModel {
  types : call_model W O E;
  functions : function_model W O Fn E;
  names : name_model W O E;
  fail : descriptor_error -> W -> E -> W -> Prop;
  reserve : O -> declaration Fn C -> effect W O E;
  discard : O -> E -> W -> W -> Prop;
  publish : O -> descriptor O Fn C -> W -> W -> Prop;
  known : W -> O -> option (descriptor O Fn C);
  slot_owner : W -> O -> option O;
  wrap : O -> O -> effect W O E;
  wrapped : W -> O -> option (O * O);
  audit : O -> text -> effect W unit E;
  load_field : O -> member_def -> effect W O E;
  store_field : O -> member_def -> option O -> effect W unit E;
  read_callback : Fn -> O -> option C -> effect W O E;
  write_callback : Fn -> O -> option O -> option C -> effect W unit E
}.
Arguments types {W O Fn C E} _.
Arguments functions {W O Fn C E} _.
Arguments names {W O Fn C E} _.
Arguments fail {W O Fn C E} _.
Arguments reserve {W O Fn C E} _.
Arguments discard {W O Fn C E} _.
Arguments publish {W O Fn C E} _.
Arguments known {W O Fn C E} _.
Arguments slot_owner {W O Fn C E} _.
Arguments wrap {W O Fn C E} _.
Arguments wrapped {W O Fn C E} _.
Arguments audit {W O Fn C E} _.
Arguments load_field {W O Fn C E} _.
Arguments store_field {W O Fn C E} _.
Arguments read_callback {W O Fn C E} _.
Arguments write_callback {W O Fn C E} _.

Definition validate {Fn C} (d : declaration Fn C) : option descriptor_error :=
  match d with
  | MethodDefinition false f =>
      match convention_of (method_flags f) with None => Some InvalidFlags | _ => None end
  | MemberDefinition f => if relative f then Some RelativeMember else None
  | _ => None
  end.

Section Descriptors.
  Context {W O Fn C E : Type}.
  Variable m : descriptor_model W O Fn C E.
  Implicit Types (cls x obj : O) (d : declaration Fn C) (w : W).

  (* Reserving space also takes the owner's reference. Interning can
     still fail, in which case the incomplete object must be dropped. *)
  Definition initialize cls d x : effect W O E :=
    λ w out after, exists result mid,
      decode_name (names m) Intern (declaration_name d) w result mid /\
      match result with
      | Raised e => out = Raised e /\ discard m x e mid after
      | Returned name =>
          let row := Descriptor cls name d in
          out = Returned x /\ publish m x row mid after /\ known m after x = Some row /\
          utf8_payload (names m) after name (declaration_name d)
      end.

  Definition create cls d : effect W O E :=
    match validate d with
    | Some why => reject (fail m why)
    | None => chain (reserve m cls d) (initialize cls d)
    end.

  Lemma created cls d w x after :
    create cls d w (Returned x) after ->
    validate d = None /\ exists name,
      known m after x = Some (Descriptor cls name d) /\
      utf8_payload (names m) after name (declaration_name d).
  Proof.
    rewrite /create. destruct (validate d); first by intros [e [[=] _]].
    rewrite chain_returned. intros [y [u [_ [[name|e] [v [_ [H Hrest]]]]]]]; last done.
    injection H as ->. split; first done. exists name. by destruct Hrest.
  Qed.

  Lemma intern_failure cls d w x u e v after :
    validate d = None -> reserve m cls d w (Returned x) u ->
    decode_name (names m) Intern (declaration_name d) u (Raised e) v ->
    discard m x e v after -> create cls d w (Raised e) after.
  Proof.
    intros Hval Hres Hdec Hdrop. rewrite /create Hval chain_raised. right.
    exists x, u. split; first done. exists (Raised e), v. done.
  Qed.

  Definition applies w obj cls := subtype (types m) w (actual_type (types m) w obj) cls.
  Definition wrapper_input w x obj :=
    exists cls, slot_owner m w x = Some cls /\ applies w obj cls = true.

  Definition new_wrapper x obj : effect W O E :=
    λ w out after, wrap m x obj w out after /\
      match out with Returned y => wrapped m after y = Some (x,obj) | Raised _ => True end.

  Definition require_type (cls : O) (action : effect W O E) : effect W O E :=
    λ w out after,
      (is_type (types m) w cls /\ action w out after) \/
      (~ is_type (types m) w cls /\ reject (fail m NeedsType) w out after).

  Definition bind_builtin (f : method_def Fn) obj cls :=
    CFunctions.create (functions m) f (Some obj) None
      (if needs_class (method_flags f) then Some cls else None).

  Definition bind_class (f : method_def Fn) cls (self arg : option O) : effect W O E :=
    λ w, match (match arg with Some t => Some t | None => actual_type (types m) w <$> self end) with
    | None => reject (fail m NeedsType) w
    | Some t => require_type t (if subtype (types m) w t cls then bind_builtin f t cls
                                 else reject (fail m WrongSubtype)) w
    end.

  Definition read_instance d cls obj (arg : option O) : effect W O E :=
    match d with
    | MethodDefinition _ f =>
        let bind := bind_builtin f obj cls in
        match needs_class (method_flags f), arg with
        | true, Some t => require_type t bind
        | _, _ => bind
        end
    | MemberDefinition f =>
        if audit_read f then chain (audit m obj (member_name f)) (λ _, load_field m obj f)
        else load_field m obj f
    | GetSetDefinition f =>
        match read_code f with
        | Some read => read_callback m read obj (closure f)
        | None => reject (fail m MissingReader)
        end
    end.

  (* tp_descr_get. A class method binds to the dynamic class even on
     class access. Other descriptors return themselves on class access. *)
  Definition bind x (row : descriptor O Fn C) (self arg : option O) : effect W O E :=
    let d := body row in
    let cls := owner row in
    match d, self with
    | MethodDefinition true f, _ => bind_class f cls self arg
    | _, None => succeed x
    | _, Some obj => λ w, if applies w obj cls then read_instance d cls obj arg w
                           else reject (fail m WrongInstance) w
    end.

  (* A null value is deletion. A method has no tp_descr_set slot. *)
  Definition set (row : descriptor O Fn C) obj (value : option O) : effect W unit E :=
    λ w, if applies w obj (owner row) then
      match body row with
      | MemberDefinition f => store_field m obj f value w
      | GetSetDefinition f =>
          match write_code f with
          | Some write => write_callback m write obj value (closure f) w
          | None => reject (fail m MissingWriter) w
          end
      | MethodDefinition _ _ => λ _ _, False
      end
    else reject (fail m WrongInstance) w.

  Lemma instance_flags cls (f : method_def Fn) :
    convention_of (method_flags f) = None ->
    create cls (MethodDefinition false f) = reject (fail m InvalidFlags).
  Proof. intros H. by rewrite /create /= H. Qed.

  Lemma bound_class x cls name (f : method_def Fn) self t w y after :
    bind x (Descriptor cls name (MethodDefinition true f)) self (Some t) w (Returned y) after ->
    is_type (types m) w t /\ subtype (types m) w t cls = true /\
    inspect (functions m) after y = Some (Builtin f (Some t) None
      (if needs_class (method_flags f) then Some cls else None)).
  Proof.
    simpl. intros [[Ht H]|[_ [e [[=] _]]]]. split; first done.
    destruct (subtype _ _ _ _); last by destruct H as [e [[=] _]].
    split; first done. by eapply CFunctions.created.
  Qed.

  Lemma deferred_flags x cls name (f : method_def Fn) self t w out after :
    convention_of (method_flags f) = None -> is_type (types m) w t ->
    subtype (types m) w t cls = true ->
    bind x (Descriptor cls name (MethodDefinition true f)) self (Some t) w out after <->
      reject (invalid (functions m) f BadCallFlags) w out after.
  Proof.
    intros Hflags Ht Hsub. rewrite /bind /= /bind_class /= /require_type Hsub.
    rewrite /bind_builtin /CFunctions.create /check_method Hflags. tauto.
  Qed.

  Lemma read_audited x cls name f obj arg w y after :
    audit_read f = true ->
    bind x (Descriptor cls name (MemberDefinition f)) (Some obj) arg w (Returned y) after ->
    exists mid, audit m obj (member_name f) w (Returned tt) mid /\
      load_field m obj f mid (Returned y) after.
  Proof.
    intros Hflag. rewrite /bind /=. destruct (applies _ _ _); last by intros [e [[=] _]].
    rewrite /read_instance Hflag chain_returned. by intros [[] [mid H]]; exists mid.
  Qed.
End Descriptors.

(* The descriptor type supplies the slots, even when an individual
   get-set definition has a null getter or setter. *)
Definition slots {Fn C Slot} (d : declaration Fn C) (read write : Slot) :=
  DescriptorSlots (Some read) (if is_data d then Some write else None).

Lemma lookup_routes {Fn C O Slot} (d : declaration Fn C) (read write : Slot)
    (lookup : O -> descriptor_slots Slot) x y :
  lookup x = slots d read write ->
  select_read lookup (Some x) (Some y) =
    (if is_data d then CallGetter x read else ReadValue y) /\
  select_write lookup (Some x) =
    (if is_data d then CallSetter x write else StoreField).
Proof. intros H. rewrite /select_read /select_write H /slots /=. by destruct (is_data d). Qed.
