From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Result Effects Text Errors Raise.
Import ListNotations.
Local Open Scope Z_scope.

(* Split a NUL-terminated UTF-8 spelling before decoding the parts.
   A supplied dictionary may already define __module__. *)
Fixpoint split_name (name : text) : option (text * text) :=
  match name with
  | [] => None
  | c :: rest =>
      match split_name rest with
      | Some (prefix, suffix) => Some (c :: prefix, suffix)
      | None => if c =? 46 then Some ([], rest) else None
      end
  end.

Lemma undotted name : split_name name = None -> ~ In 46 name.
Proof.
  induction name as [|c rest IH]; [auto|]. simpl.
  destruct (split_name rest) as [[p s]|]; [discriminate|].
  destruct (c =? 46) eqn:Hc; [discriminate|]. apply Z.eqb_neq in Hc.
  intros _ [Heq|Hin]; [congruence|exact (IH eq_refl Hin)].
Qed.

Lemma split_name_sound name prefix suffix :
  split_name name = Some (prefix, suffix) ->
  name = prefix ++ 46 :: suffix /\ ~ In 46 suffix.
Proof.
  induction name as [|c rest IH] in prefix, suffix |- *; [discriminate|].
  simpl. destruct (split_name rest) as [[p s]|] eqn:Hrest.
  - intros H. injection H as <- <-. destruct (IH p s eq_refl) as [-> Hin]. auto.
  - destruct (c =? 46) eqn:Hdot; [|discriminate].
    apply Z.eqb_eq in Hdot. subst c. intros H. injection H as <- <-.
    split; [reflexivity|]. now apply undotted.
Qed.

Example last_dot : split_name [97;46;98;46;67] = Some ([97;46;98],[67]).
Proof. reflexivity. Qed.

Inductive setup_error := UnqualifiedName | NotImportSubclass | MissingMessage.
Inductive field := Doc | ModuleName.
Inductive creator := Plain | Documented (doc : option text).
Definition documentation mode := match mode with Plain => None | Documented doc => doc end.

(* A tuple base is passed as-is. Wrapping an individual base can fail. *)
Inductive bases (O : Type) :=
  | Single (base : O)
  | Existing (tuple : O) (items : list O).
Arguments Single {O} _.
Arguments Existing {O} _ _.

Record import_fields (O : Type) := Fields {
  message : O;
  name : O;
  path : O;
  name_from : O
}.
Arguments Fields {O} _ _ _ _.

Record setup_model (W O E : Type) := {
  raising_model : raiser W O E;
  root_exception : O;
  import_error : O;
  fail : setup_error -> raising W E;
  dictionary : W -> O -> Prop;
  new_dict : effect W O E;
  contains_module : O -> effect W bool E;
  put_utf8 : O -> field -> text -> effect W unit E;
  make_class : text -> bases O -> O -> effect W O E;
  declared : W -> O -> text -> text -> option text -> Prop;
  check_subclass : O -> O -> effect W bool E;
  make_import : O -> import_fields O -> effect W O E;
  attributes : W -> E -> option (import_fields O)
}.
Arguments raising_model {W O E} _.
Arguments root_exception {W O E} _.
Arguments import_error {W O E} _.
Arguments fail {W O E} _.
Arguments dictionary {W O E} _.
Arguments new_dict {W O E} _.
Arguments contains_module {W O E} _.
Arguments put_utf8 {W O E} _.
Arguments make_class {W O E} _.
Arguments declared {W O E} _.
Arguments check_subclass {W O E} _.
Arguments make_import {W O E} _.
Arguments attributes {W O E} _.

Section Setup.
  Context {W O E : Type}.
  Variable model : setup_model W O E.
  Let r := raising_model model.
  Let view := exceptions (errors r).

  Definition valid_dict (w : W) (dict : option O) :=
    match dict with None => True | Some d => dictionary model w d end.

  Definition using_dict (dict : option O) (next : O -> effect W O E) :=
    match dict with
    | Some d => next d
    | None => chain (new_dict model) (fun d => cleanup (release r) d (next d))
    end.

  Definition base_plan (w : W) (base : option O) :=
    let obj := match base with None => root_exception model | Some b => b end in
    match group_items view w obj with
    | Some items => Existing obj items
    | None => Single obj
    end.

  Definition build prefix suffix base d :=
    chain (contains_module model d) (fun present =>
      chain (if present then succeed tt else put_utf8 model d ModuleName prefix)
        (fun _ w => make_class model suffix (base_plan w base) d w)).

  Definition plain full base dict : effect W O E :=
    match split_name full with
    | None => reject (fail model UnqualifiedName)
    | Some (prefix,suffix) => using_dict dict (build prefix suffix base)
    end.

  (* WithDoc allocates a missing namespace and writes any docstring
     before the ordinary constructor even looks for a dot. *)
  Definition create mode full base dict : effect W O E :=
    match mode with
    | Plain => plain full base dict
    | Documented doc =>
        using_dict dict (fun d =>
          chain (match doc with None => succeed tt | Some s => put_utf8 model d Doc s end)
            (fun _ => plain full base (Some d)))
    end.

  (* A custom metaclass can return arbitrary objects. In the default
     case clients get an actual exception type with the requested name. *)
  Definition new_exception mode full base dict : effect W O E :=
    fun w out after => create mode full base dict w out after /\
      match out, base, dict with
      | Returned cls, None, None =>
          class_valid view after cls /\ subclass view after cls (root_exception model) = true /\
          exists prefix suffix, split_name full = Some (prefix,suffix) /\
            declared model after cls prefix suffix (documentation mode)
      | _, _, _ => True
      end.

  Lemma unqualified mode full base dict w out after :
    split_name full = None -> new_exception mode full base dict w out after ->
    exists e, out = Raised e.
  Proof.
    intros Hname [H _]. destruct out as [x|e]; [|eauto].
    destruct mode; simpl in H; unfold plain in H; rewrite Hname in H.
    - destruct H as [e [He _]]. discriminate.
    - destruct dict as [d|]; simpl in H.
      + apply chain_returned in H. destruct H as [? [? [_ [e [He _]]]]]. discriminate.
      + apply chain_returned in H. destruct H as [? [? [_ [? [H _]]]]].
        apply chain_returned in H. destruct H as [? [? [_ [e [He _]]]]]. discriminate.
  Qed.

  Lemma default_class mode full w cls after :
    new_exception mode full None None w (Returned cls) after ->
    class_valid view after cls /\ subclass view after cls (root_exception model) = true /\
      exists prefix suffix, full = prefix ++ 46 :: suffix /\ ~ In 46 suffix /\
        declared model after cls prefix suffix (documentation mode).
  Proof.
    intros [_ [Hcls [Hsub [prefix [suffix [Hname Hdecl]]]]]].
    destruct (split_name_sound _ _ _ Hname). repeat split; eauto.
  Qed.

  Definition normalize_arg (x : option O) :=
    match x with None => none_object view | Some obj => obj end.

  Definition fields msg modname file :=
    Fields msg (normalize_arg modname) (normalize_arg file) (none_object view).

  (* Capture all three keywords, including name_from=None. Only the
     built-in constructor guarantees the corresponding field values. *)
  Definition construct cls args : effect W O E :=
    fun w out after => make_import model cls args w out after /\
      match out with
      | Raised _ => True
      | Returned value => cls = import_error model ->
          exists e, instance_of view after value = Some e /\
            class_of view after e = cls /\ attributes model after e = Some args
      end.

  Definition invoke cls msg modname file : raising W E :=
    match msg with
    | None => fail model MissingMessage
    | Some value => raise_constructed r (construct cls (fields value modname file))
    end.

  (* The target ImportError is a built-in class. For a known exception
     type the subtype check reads the hierarchy directly. Other objects
     can trigger Python code, for example via __bases__. *)
  Definition is_subclass cls : effect W bool E :=
    fun w out after =>
      (class_valid view w cls -> succeed (subclass view w cls (import_error model)) w out after) /\
      (~ class_valid view w cls -> check_subclass model cls (import_error model) w out after).

  Definition set_subclass cls msg modname file :=
    then_raise (is_subclass cls) (fun ok =>
      if ok then invoke cls msg modname file else fail model NotImportSubclass).

  Definition set_import msg modname file := invoke (import_error model) msg modname file.

  Lemma known_subclass cls msg modname file w e after :
    class_valid view w cls ->
    set_subclass cls msg modname file w e after <->
      (if subclass view w cls (import_error model)
       then invoke cls msg modname file else fail model NotImportSubclass) w e after.
  Proof.
    intros Hvalid. split.
    - intros [[H _]|[ok [mid [[H _] Hnext]]]].
      + destruct (H Hvalid) as [Hbad _]. discriminate.
      + destruct (H Hvalid) as [Hok ->]. injection Hok as ->. assumption.
    - intros H. right. exists (subclass view w cls (import_error model)), w.
      split; [|assumption]. split; [intros _; split; reflexivity|contradiction].
  Qed.

  Lemma default_subclass msg modname file w e after :
    class_valid view w (import_error model) ->
    set_subclass (import_error model) msg modname file w e after <->
      set_import msg modname file w e after.
  Proof.
    intros H. rewrite known_subclass, subclass_refl by assumption. reflexivity.
  Qed.

  (* The reusable normalization model allows metaclass callbacks. When
     informed that the built-in type check is direct, it must reuse the
     exact instance produced by ImportError. Chaining and finalizers may
     still affect the world after the fields have been initialized. *)
  Definition direct_check :=
    forall w ex out after, class_of view w ex = import_error model ->
      check_instance (errors r) ex (import_error model) w out after ->
      out = Returned true /\ after = w.

  Lemma builtin_installed w x ex e after :
    direct_check -> instance_of view w x = Some ex ->
    class_of view w ex = import_error model ->
    install r x w e after -> e = ex /\ chain_exception (errors r) (handled view w) ex w after.
  Proof.
    intros Hcheck Hx Hcls Hset. unfold install in Hset. fold view in Hset.
    rewrite Hx, Hcls in Hset.
    inversion Hset as [err mid ? Hnorm Hchain|err ? Hnorm]; subst;
      inversion Hnorm; subst; try discriminate;
      repeat match goal with H : Some _ = Some _ |- _ => injection H; clear H; intros; subst end.
    all: unfold view in *.
    all: try match goal with
    | H : forall x, Some _ = Some x -> instance_of _ _ x = None |- _ =>
        specialize (H _ eq_refl); congruence
    end.
    all: match goal with
    | Ha : instance_of _ _ _ = Some ?actual, Hc : check_instance _ ?actual _ _ _ _ |- _ =>
        rewrite Hx in Ha; injection Ha as <-;
        destruct (Hcheck _ _ _ _ Hcls Hc) as [Hret Hmid]; try discriminate; subst; auto
    end.
  Qed.

  Lemma builtin_import msg modname file w e after :
    direct_check -> set_import (Some msg) modname file w e after ->
    make_import model (import_error model) (fields msg modname file) w (Raised e) after \/
    exists x mid ready,
      make_import model (import_error model) (fields msg modname file) w (Returned x) mid /\
      instance_of view mid x = Some e /\ class_of view mid e = import_error model /\
      attributes model mid e = Some (fields msg modname file) /\
      chain_exception (errors r) (handled view mid) e mid ready /\
      release r x (Some e) ready after.
  Proof.
    intros Hcheck [[H _]|[x [mid [[H Hargs] [ready [Hset Hdrop]]]]]]; [auto|].
    destruct (Hargs eq_refl) as [ex [Hx [Hcls Hfields]]].
    destruct (builtin_installed _ _ _ _ _ Hcheck Hx Hcls Hset) as [-> Hchain].
    right. exists x, mid, ready. auto 8.
  Qed.
End Setup.
