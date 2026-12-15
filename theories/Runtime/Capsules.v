From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import base decidable list.
From SnakeEyes.Runtime Require Import Result Text Lookup Names.
Import ListNotations.

(* P denotes non-null pointer identities. The opaque payload, context
   and destructor can use different pointer representations in a binding.
   A name stores both its address and its bytes, without copying them. *)
Record capsule (P : Type) := Capsule {
  pointer : P;
  label : option (P * text);
  destructor : option P;
  context : option P
}.
Arguments Capsule {P} _ _ _ _.
Arguments pointer {P} _.
Arguments label {P} _.
Arguments destructor {P} _.
Arguments context {P} _.

Inductive accessor := Name | Context | Destructor.
Inductive edit (P : Type) :=
| SetPointer (p : option P)
| SetName (n : option (P * text))
| SetDestructor (d : option P)
| SetContext (c : option P).
Arguments SetPointer {P} _.
Arguments SetName {P} _.
Arguments SetDestructor {P} _.
Arguments SetContext {P} _.

Definition project {P} which (c : capsule P) :=
  match which with
  | Name => fst <$> label c
  | Context => context c
  | Destructor => destructor c
  end.

Inductive component := Payload | NameField | DestructorField | ContextField.
Definition component_of {P} (patch : edit P) :=
  match patch with
  | SetPointer _ => Payload | SetName _ => NameField
  | SetDestructor _ => DestructorField | SetContext _ => ContextField
  end.

Definition address_of {P} (patch : edit P) :=
  match patch with
  | SetPointer p | SetDestructor p | SetContext p => p
  | SetName n => fst <$> n
  end.

Definition replace {P} (c : capsule P) patch :=
  match patch with
  | SetPointer None => None
  | SetPointer (Some p) => Some (Capsule p (label c) (destructor c) (context c))
  | SetName n => Some (Capsule (pointer c) n (destructor c) (context c))
  | SetDestructor d => Some (Capsule (pointer c) (label c) d (context c))
  | SetContext v => Some (Capsule (pointer c) (label c) (destructor c) v)
  end.

Definition initial {P} (p : option P) name d :=
  match p with None => None | Some addr => Some (Capsule addr name d None) end.

Inductive capsule_problem := NullPointer | NotCapsule | WrongName | InvalidImport | CopyFailed.

Record capsule_model (W O P E : Type) := {
  contents : W -> O -> option (capsule P);
  allocate : capsule P -> W -> api_result O E -> W -> Prop;
  write : O -> capsule P -> W -> W -> Prop;
  failure : capsule_problem -> W -> E -> W -> Prop;
  invoke_destructor : P -> O -> option E -> W -> W -> Prop;
  retire : O -> W -> W -> Prop
}.
Arguments contents {W O P E} _.
Arguments allocate {W O P E} _.
Arguments write {W O P E} _.
Arguments failure {W O P E} _.
Arguments invoke_destructor {W O P E} _.
Arguments retire {W O P E} _.

Section Operations.
  Context {W O P E : Type}.
  Variable model : capsule_model W O P E.

  Definition invalid {A} why w (out : api_result A E) after :=
    exists e, out = Raised e /\ failure model why w e after.

  Definition create candidate w out after :=
    match candidate with
    | None => invalid NullPointer w out after
    | Some c => allocate model c w out after /\
        match out with Returned obj => contents model after obj = Some c | Raised _ => True end
    end.

  Definition view w (obj : option O) :=
    match obj with Some x => contents model w x | None => None end.

  Definition agrees (c : capsule P) (expected : option text) :=
    bool_decide ((snd <$> label c) = expected).

  Definition find w obj expected :=
    match view w obj with
    | Some c => if agrees c expected then Some (pointer c) else None
    | None => None
    end.
  Definition valid w obj expected := bool_decide (is_Some (find w obj expected)).

  Definition read_pointer obj expected w out after :=
    match view w obj with
    | None => invalid NotCapsule w out after
    | Some c => if agrees c expected then out = Returned (Some (pointer c)) /\ after = w
                else invalid WrongName w out after
    end.

  Definition read which obj w out after :=
    match view w obj with
    | None => invalid NotCapsule w out after
    | Some c => out = Returned (project which c) /\ after = w
    end.

  Lemma invalid_find w obj expected :
    valid w obj expected = false -> find w obj expected = None.
  Proof. unfold valid. intros H. apply bool_decide_eq_false in H.
    destruct (find w obj expected); [exfalso; eauto | done]. Qed.

  Lemma read_valid w obj expected out after :
    valid w obj expected = true ->
    read_pointer obj expected w out after ->
    out = Returned (find w obj expected) /\ after = w.
  Proof.
    unfold valid, find, read_pointer.
    destruct (view w obj) as [c|]; last discriminate.
    destruct (agrees c expected); [auto | discriminate].
  Qed.

  Lemma created_pointer w x p name d start out after :
    create (initial (Some p) name d) start (Returned x) w ->
    read_pointer (Some x) (snd <$> name) w out after ->
    out = Returned (Some p) /\ after = w.
  Proof.
    intros [_ H]. unfold read_pointer, view. rewrite H. unfold agrees. simpl.
    rewrite bool_decide_true; auto.
  Qed.

  Definition update obj patch w out after :=
    match obj with
    | None => invalid NotCapsule w out after
    | Some x =>
        match contents model w x with
        | None => invalid NotCapsule w out after
        | Some c =>
            match replace c patch with
            | None => invalid NullPointer w out after
            | Some next => out = Returned tt /\ write model x next w after /\
                           contents model after x = Some next
            end
        end
    end.

  Lemma update_context x w c value out after :
    contents model w x = Some c ->
    update (Some x) (SetContext value) w out after ->
    out = Returned tt /\ forall r final, read Context (Some x) after r final ->
      r = Returned value /\ final = after.
  Proof.
    intros Hc. unfold update. rewrite Hc. intros [-> [_ Hafter]]. split; [done|].
    unfold read, view. rewrite Hafter. auto.
  Qed.

  (* Replacing the destructor does not invoke the old one. Destruction
     uses the slot at entry and passes the capsule itself to the callback.
     The callback must preserve the pending indicator. *)
  Definition destroy x w err after :=
    exists c mid, contents model w x = Some c /\
      (match destructor c with None => mid = w | Some d => invoke_destructor model d x err w mid end) /\
      retire model x mid after /\ contents model after x = None.
End Operations.

(* Dotted imports resolve only the first component as a module. All
   later components are attribute lookups, including empty components. *)
Fixpoint dotted (name : text) : text * list text :=
  match name with
  | [] => ([], [])
  | b :: more =>
      let '(first, rest) := dotted more in
      if Z.eqb b 46%Z then ([], first :: rest) else (b :: first, rest)
  end.

Example dotted_path :
  dotted [97;46;98;46;99]%Z = ([97], [[98]; [99]])%Z.
Proof. reflexivity. Qed.

Record import_model (W O P E : Type) := {
  capsules : capsule_model W O P E;
  names : name_model W O E;
  import_module : text -> W -> api_result O E -> W -> Prop;
  wrap_import_error : text -> E -> W -> E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments capsules {W O P E} _.
Arguments names {W O P E} _.
Arguments import_module {W O P E} _.
Arguments wrap_import_error {W O P E} _.
Arguments release {W O P E} _.

Section Import.
  Context {W O P E : Type}.
  Variable model : import_model W O P E.
  Variable full_name : text.

  Inductive resolve : list text -> O -> W -> api_result (option P) E -> W -> Prop :=
  | Found obj w p after : find (capsules model) w (Some obj) (Some full_name) = Some p ->
      release model obj None w after -> resolve [] obj w (Returned (Some p)) after
  | BadImport obj w e mid after : find (capsules model) w (Some obj) (Some full_name) = None ->
      failure (capsules model) InvalidImport w e mid ->
      release model obj (Some e) mid after -> resolve [] obj w (Raised e) after
  | AttributeError part rest obj w e mid after :
      read_name (names model) Lookup.Attribute obj part w (Raised e) mid ->
      release model obj (Some e) mid after ->
      resolve (part :: rest) obj w (Raised e) after
  | AttributeValue part rest obj w y mid resumed out after :
      read_name (names model) Lookup.Attribute obj part w (Returned y) mid ->
      release model obj None mid resumed ->
      resolve rest y resumed out after -> resolve (part :: rest) obj w out after.

  Inductive import_call (w : W) : api_result (option P) E -> W -> Prop :=
  | NoCopy e after : failure (capsules model) CopyFailed w e after -> import_call w (Raised e) after
  | NoModule e mid wrapped after :
      import_module model (fst (dotted full_name)) w (Raised e) mid ->
      wrap_import_error model (fst (dotted full_name)) e mid wrapped after ->
      import_call w (Raised wrapped) after
  | Imported x mid out after :
      import_module model (fst (dotted full_name)) w (Returned x) mid ->
      resolve (snd (dotted full_name)) x mid out after -> import_call w out after.

  Lemma resolve_nonnull path obj w p after :
    resolve path obj w (Returned p) after -> is_Some p.
  Proof.
    intros Hr. remember (Returned p : api_result (option P) E) as result eqn:Heq in Hr.
    induction Hr; inversion Heq; subst; eauto.
  Qed.

  Lemma import_nonnull w p after :
    import_call w (Returned p) after -> is_Some p.
  Proof. intros Hi. inversion Hi; subst. eapply resolve_nonnull; eassumption. Qed.
End Import.
