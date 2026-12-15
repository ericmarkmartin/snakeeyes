From Stdlib Require Import ZArith List Bool Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Calls TypeInfo.
Import ListNotations.
Local Open Scope Z_scope.

(* Handles for slot values are abstract. Only a binding knows how a
   function, a definition table or a reference is represented. *)
Record declaration (P : Type) := Declare {
  type_name : text;
  basic : Z;
  item : Z;
  initial_flags : Z;
  entries : list (Z * option P)
}.
Arguments Declare {P} _ _ _ _ _.
Arguments type_name {P} _.
Arguments basic {P} _.
Arguments item {P} _.
Arguments initial_flags {P} _.
Arguments entries {P} _.

Inductive constructor := FromSpec | WithBases | FromModule | FromMeta.
Record arguments (A S : Type) := Inputs {
  meta_arg : A;
  module_arg : A;
  declaration_arg : S;
  bases_arg : A
}.
Arguments Inputs {A S} _ _ _ _.
Arguments meta_arg {A S} _.
Arguments module_arg {A S} _.
Arguments declaration_arg {A S} _.
Arguments bases_arg {A S} _.

Definition request O P := arguments (option O) (declaration P).

Definition permitted {O P} how (req : request O P) :=
  match how with
  | FromSpec => meta_arg req = None /\ module_arg req = None /\ bases_arg req = None
  | WithBases => meta_arg req = None /\ module_arg req = None
  | FromModule => meta_arg req = None
  | FromMeta => True
  end.

(* Later ordinary entries replace earlier entries at the same index. *)
Definition slot_input {P} (spec : declaration P) index :=
  fold_left (fun previous entry => if fst entry =? index then snd entry else previous)
            (entries spec) None.

Definition valid_slots {P} last (spec : declaration P) :=
  Forall (fun entry => 1 <= fst entry <= last) (entries spec).

Record class_plan (O : Type) := Plan {
  parents : list O;
  primary : O;
  metaclass : O
}.
Arguments Plan {O} _ _ _.
Arguments parents {O} _.
Arguments primary {O} _.
Arguments metaclass {O} _.

Record creation_model (W O P E : Type) := {
  types : type_model W O P E;
  object_type : O;
  (* Well-formed inputs and stable structural fields at publication.
     This does not require stable behavior of an arbitrary callback. *)
  admissible : W -> request O P -> Prop;
  tuple_contents : W -> O -> option (list O);
  object_at_slot : W -> P -> O;
  select_meta : W -> option O -> list O -> O -> Prop;
  best_base : W -> list O -> O -> Prop;
  custom_constructor : W -> O -> bool;
  variable_base : W -> O -> bool;
  tail_items : W -> O -> declaration P -> bool;
  basicsize : W -> O -> Z;
  (* Preparation includes name decoding, slot validation, base
     normalization, metaclass selection and deprecated-path warnings. *)
  prepare : constructor -> request O P -> effect W (class_plan O) E;
  (* Installation includes allocation, readiness, metaclass code,
     publication and all error cleanup. *)
  install : request O P -> class_plan O -> effect W O E;
  declared_base_list : W -> O -> list O;
  (* Which assigned slots survive inheritance, special slot fixups,
     callbacks and any finalizers on this execution path? *)
  stable_slot : request O P -> W -> O -> W -> Z -> Prop;
  ready_input : W -> O -> Prop;
  initialize_type : O -> effect W unit E
}.
Arguments types {W O P E} _.
Arguments object_type {W O P E} _.
Arguments admissible {W O P E} _.
Arguments tuple_contents {W O P E} _.
Arguments object_at_slot {W O P E} _.
Arguments select_meta {W O P E} _.
Arguments best_base {W O P E} _.
Arguments custom_constructor {W O P E} _.
Arguments variable_base {W O P E} _.
Arguments tail_items {W O P E} _.
Arguments basicsize {W O P E} _.
Arguments prepare {W O P E} _.
Arguments install {W O P E} _.
Arguments declared_base_list {W O P E} _.
Arguments stable_slot {W O P E} _.
Arguments ready_input {W O P E} _.
Arguments initialize_type {W O P E} _.

Section Create.
  Context {W O P E : Type}.
  Variable model : creation_model W O P E.
  Variable last alignment : Z.
  Let info := types model.
  Implicit Types req : request O P.

  Definition base_list req w :=
    let spec := declaration_arg req in
    match bases_arg req with
    | Some x => Some (match tuple_contents model w x with
                      | Some xs => xs | None => [x] end)
    | None =>
        match slot_input spec 49 with
        | Some ptr => tuple_contents model w (object_at_slot model w ptr)
        | None =>
            match slot_input spec 48 with
            | Some ptr => Some [object_at_slot model w ptr]
            | None => Some [object_type model]
            end
        end
    end.

  Lemma explicit_bases req w x bases :
    bases_arg req = Some x -> tuple_contents model w x = Some bases ->
    base_list req w = Some bases.
  Proof. intros Hx Htuple. unfold base_list. now rewrite Hx, Htuple. Qed.

  Lemma tuple_slot_wins req w ptr :
    bases_arg req = None -> slot_input (declaration_arg req) 49 = Some ptr ->
    base_list req w = tuple_contents model w (object_at_slot model w ptr).
  Proof. intros Hx Hptr. unfold base_list. now rewrite Hx, Hptr. Qed.

  Definition approved how req w plan :=
    let spec := declaration_arg req in
    valid_slots last spec /\
    base_list req w = Some (parents plan) /\
    select_meta model w (meta_arg req) (parents plan) (metaclass plan) /\
    (how = FromMeta -> custom_constructor model w (metaclass plan) = false) /\
    best_base model w (parents plan) (primary plan) /\
    In (primary plan) (parents plan) /\
    (basic spec < 0 -> variable_base model w (primary plan) = true ->
       tail_items model w (primary plan) spec = true).

  Definition placement req base w cls after :=
    let n := basic (declaration_arg req) in
    if n <? 0 then
      exists ext, reserved info after cls = Some ext /\
        base_size ext = basicsize model w base /\ requested ext = -n /\
        basicsize model after cls = extended_size alignment ext
    else basicsize model after cls = (if n =? 0 then basicsize model w base else n).

  Definition constructed req plan w cls after :=
    usable info after cls /\ heap_type info after cls = true /\
    associated info after cls = module_arg req /\
    actual_type (calls info) after cls = metaclass plan /\
    declared_base_list model after cls = parents plan /\
    placement req (primary plan) w cls after /\
    (forall id value, stable_slot model req w cls after id ->
       slot_input (declaration_arg req) id = Some value ->
       slots info after cls id = Some value).

  Definition create how req : effect W O E :=
    chain (prepare model how req) (fun plan mid out after =>
      approved how req mid plan /\ install model req plan mid out after /\
      match out with
      | Returned cls => constructed req plan mid cls after
      | Raised _ => True
      end).

  Lemma created how req w cls after :
    create how req w (Returned cls) after ->
    exists plan mid, approved how req mid plan /\ constructed req plan mid cls after.
  Proof.
    unfold create. rewrite chain_returned.
    intros (plan & mid & _ & Hplan & _ & H). exists plan, mid. auto.
  Qed.

  Lemma invalid_declaration how req w out after :
    ~ valid_slots last (declaration_arg req) -> create how req w out after ->
    exists e, out = Raised e.
  Proof.
    intros Hbad H. destruct out as [cls|e]; [|now exists e].
    destruct (created _ _ _ _ _ H) as (plan & mid & [Hslots _] & _). contradiction.
  Qed.

  Lemma created_slot how req w cls after index value :
    slot_input (declaration_arg req) index = Some value ->
    (forall mid plan, prepare model how req w (Returned plan) mid ->
       install model req plan mid (Returned cls) after -> stable_slot model req mid cls after index) ->
    create how req w (Returned cls) after ->
    usable info after cls /\ slots info after cls index = Some value.
  Proof.
    intros Hinput Hstable H. unfold create in H. rewrite chain_returned in H.
    destruct H as (plan & mid & Hprep & _ & Hinstall & Hready & _ & _ & _ & _ & _ & Hslots).
    split; [assumption|]. apply Hslots; [exact (Hstable mid plan Hprep Hinstall)|assumption].
  Qed.

  Lemma created_module how req w cls after :
    create how req w (Returned cls) after -> origin info after cls = module_arg req.
  Proof.
    intros H. destruct (created _ _ _ _ _ H) as (plan & mid & _ & _ & Hheap & Hmodule & _).
    unfold origin. now rewrite Hheap.
  Qed.

  Definition make_ready cls : effect W unit E :=
    fun w out after =>
      (ready info w cls -> out = Returned tt /\ after = w) /\
      (~ ready info w cls -> initialize_type model cls w out after) /\
      match out with Returned _ => usable info after cls | Raised _ => True end.

  Lemma ready_idempotent cls w out mid again after :
    make_ready cls w (Returned out) mid -> make_ready cls mid again after ->
    again = Returned tt /\ after = mid.
  Proof. intros [_ [_ [_ Hready]]] [H _]. auto. Qed.
End Create.
