From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Methods Lookup Calls TypeChecks.
Require SnakeEyes.Runtime.Metadata.

Definition checker_name which := Metadata.ascii
  (match which with
   | InstanceTest => "__instancecheck__" | SubclassTest => "__subclasscheck__"
   end)%string.

(* Cells with an exact metatype have the storage shape of classes.
   Subclasses of the metatype can also have this shape. The fallback
   identifier is only consulted on a missing or retired object. *)
Record check_profile (W Id Slot E : Type) `{Countable Id} := {
  checker_methods : method_model W Id Slot E;
  ordinary_calls : call_model W Id E;
  type_object : Id;
  fallback_type : Id;
  different_fallback : fallback_type ≠ type_object;
  type_layout : forall w x d,
    object_at (graph (method_attrs checker_methods) w) x d ->
    class_id d = type_object -> exists bases, kind d = ClassBases bases;
  union_members : W -> Id -> option (list Id);
  attributes_lookup : lookup_model W Id E;
  class_name_id : Id;
  abstract_class : type_test -> Id -> Id -> effect W bool E;
  answer_truth : Id -> effect W bool E;
  check_release : Id -> option E -> W -> W -> Prop;
  enter_check : type_test -> effect W unit E;
  leave_check : type_test -> option E -> W -> W -> Prop
}.
Arguments check_profile _ _ _ _ {_ _}.
Arguments checker_methods {W Id Slot E _ _} _.
Arguments ordinary_calls {W Id Slot E _ _} _.
Arguments type_object {W Id Slot E _ _} _.
Arguments fallback_type {W Id Slot E _ _} _.
Arguments different_fallback {W Id Slot E _ _} _.
Arguments type_layout {W Id Slot E _ _} _.
Arguments union_members {W Id Slot E _ _} _.
Arguments attributes_lookup {W Id Slot E _ _} _.
Arguments class_name_id {W Id Slot E _ _} _.
Arguments abstract_class {W Id Slot E _ _} _.
Arguments answer_truth {W Id Slot E _ _} _.
Arguments check_release {W Id Slot E _ _} _.
Arguments enter_check {W Id Slot E _ _} _.
Arguments leave_check {W Id Slot E _ _} _.

Section Graph.
  Context {W Slot E : Type} `{Countable Id}.
  Variable profile : check_profile W Id Slot E.
  Local Notation methods := (checker_methods profile).
  Local Notation attrs := (method_attrs methods).
  Local Notation other := (ordinary_calls profile).

  Definition dynamic_class w x :=
    match graph attrs w !! x with
    | Some (Some d) => class_id d
    | _ => fallback_type profile
    end.

  Definition class_bit w x :=
    match graph attrs w !! x with
    | Some (Some d) => match kind d with ClassBases _ => true | _ => false end
    | _ => false
    end.

  Lemma class_bit_iff w x : class_bit w x = true <-> is_class (graph attrs w) x.
  Proof.
    split.
    - rewrite /class_bit. destruct (graph attrs w !! x) as [[d|]|] eqn:Hd; try discriminate.
      destruct (kind d) eqn:Hkind; try discriminate. intros _. by eexists d, _.
    - intros (d & bases & Hx & Hkind). by rewrite /class_bit Hx Hkind.
  Qed.

  Lemma plain_bit w x : dynamic_class w x = type_object profile -> class_bit w x = true.
  Proof.
    rewrite /dynamic_class /class_bit. destruct (graph attrs w !! x) as [[d|]|] eqn:Hd;
      try by intros Hbad; apply (different_fallback profile) in Hbad.
    intros Htype. destruct (type_layout profile w x d Hd Htype) as [bases ->]. done.
  Qed.

  Definition class_groups w target :=
    match graph attrs w !! target with
    | Some (Some d) =>
        match kind d with
        | TupleItems entries => Some entries
        | _ => union_members profile w target
        end
    | _ => None
    end.

  Definition raw_subtype w x y := bool_decide (x = y ∨ y ∈ ancestors attrs w x).

  Definition graph_calls : call_model W Id E :=
    {| tuple_args := tuple_args other; dict_args := dict_args other; dispatch := dispatch other;
       Calls.invoke := Calls.invoke other; actual_type := dynamic_class;
       is_type := λ w, is_class (graph attrs w); flags := flags other; subtype := raw_subtype;
       test_type := test_type other; type_field_value := type_field_value other;
       is_text := is_text other |}.

  (* A checker is a special method on the target's class, even when
     the target has a shadowing attribute in its own dictionary. *)
  Definition find_checker which w target := find_special attrs (checker_name which) w target.

  Definition bind_checker which target : effect W (option Id) E :=
    λ w, match find_checker which w target with
    | Some d => chain (descriptor_value attrs d target) (λ f, succeed (Some f)) w
    | None => succeed None w
    end.

  Definition method_check_model : check_model W Id E.
  Proof.
    refine {| base := graph_calls; metatype := type_object profile; class_object := class_bit;
       class_iff := class_bit_iff; plain_class := plain_bit; subtype_refl := _;
       group := class_groups;
       lookup_class := λ x, optional_lookup (attributes_lookup profile) Attribute x
                              (class_name_id profile);
       abstract_test := abstract_class profile; lookup_checker := bind_checker;
       invoke_checker := λ checker x, call_function methods checker [x];
       truth := answer_truth profile; release := check_release profile;
       enter := enter_check profile; leave := leave_check profile |}.
    intros w x _. apply bool_decide_eq_true. by left.
  Defined.

  Definition method_calls := tested_calls method_check_model.

  Lemma instance_route w x cls d :
    object_at (graph attrs w) x d -> class_id d = cls ->
    route method_check_model InstanceTest x cls w = ExactInstance.
  Proof.
    intros Hx Hcls. change ((if bool_decide (dynamic_class w x = cls) then
      ExactInstance else ordinary_route method_check_model w cls) = ExactInstance).
    rewrite /dynamic_class Hx Hcls. by case_bool_decide.
  Qed.

  Lemma tuple_group w target d entries :
    object_at (graph attrs w) target d -> kind d = TupleItems entries ->
    ordinary_route method_check_model w target = Grouped entries.
  Proof.
    intros Ht Hkind.
    change ((if bool_decide (dynamic_class w target = type_object profile) then PlainType
            else match class_groups w target with Some l => Grouped l | None => SpecialCheck end)
      = Grouped entries).
    case_bool_decide as Htype.
    - apply plain_bit in Htype. by rewrite /class_bit Ht Hkind in Htype.
    - by rewrite /class_groups Ht Hkind.
  Qed.

  Lemma installed_checker which w target d c f :
    object_at (graph attrs w) target d -> object_at (graph attrs w) (class_id d) c ->
    attributes c !! checker_name which = Some f -> find_checker which w target = Some f.
  Proof. apply class_field_here. Qed.

  Lemma inherited_checker which w target d c :
    object_at (graph attrs w) target d -> object_at (graph attrs w) (class_id d) c ->
    attributes c !! checker_name which = None ->
    find_checker which w target =
      first_field (graph attrs w) (ancestors attrs w (class_id d)) (checker_name which).
  Proof. apply class_field_inherited. Qed.

  Lemma descriptor_error which w target d e after :
    find_checker which w target = Some d ->
    (bind_checker which target w (Raised e) after <->
     descriptor_value attrs d target w (Raised e) after).
  Proof.
    intros Hd. rewrite /bind_checker Hd chain_raised. split; last by left.
    intros [Herror|(x & mid & _ & Hbad & _)]; first done. discriminate.
  Qed.

  Lemma special_method which x target w out after d :
    find_checker which w target = Some d ->
    (special method_check_model which x target w out after <->
      chain (descriptor_value attrs d target)
        (λ checker, TypeChecks.invoke method_check_model which checker x) w out after).
  Proof.
    intros Hd. split.
    - intros (found & mid & Hbind & Hbody).
      change (bind_checker which target w found mid) in Hbind.
      rewrite /bind_checker Hd in Hbind.
      destruct Hbind as [[checker|e] [first [Hget [-> ->]]]].
      + by exists (Returned checker), first.
      + by exists (Raised e), first.
    - intros [[checker|e] [first [Hget Hbody]]].
      + exists (Returned (Some checker)), first. split; last done.
        change (bind_checker which target w (Returned (Some checker)) first).
        rewrite /bind_checker Hd. by exists (Returned checker), first.
      + exists (Raised e), first. split; last done. by apply (descriptor_error _ _ _ d).
  Qed.

  Lemma special_missing which x target w out after :
    find_checker which w target = None ->
    (special method_check_model which x target w out after <->
      ordinary method_check_model which x target w out after).
  Proof.
    intros Hnone. split.
    - intros (found & mid & Hbind & Hbody).
      change (bind_checker which target w found mid) in Hbind.
      rewrite /bind_checker Hnone in Hbind. by destruct Hbind as [-> ->].
    - intros Hbody. exists (Returned None),w. split; last done.
      change (bind_checker which target w (Returned None) w). by rewrite /bind_checker Hnone.
  Qed.

  Definition member_step which x entries :=
    chain (enter_check profile which)
      (λ _, cleanup (λ _ : unit, leave_check profile which) tt
        (check_list method_check_model which x entries)).

  Lemma grouped_check which x target w out after entries :
    route method_check_model which x target w = Grouped entries ->
    (check method_check_model which x target w out after <->
      member_step which x entries w out after).
  Proof.
    intros Hroute. split.
    - intros Hcheck. inversion Hcheck; subst; try congruence.
      + exists (Raised e),after. split; first done. done.
      + match goal with
        | Hmem : check_list _ _ _ ?actual _ _ _ |- _ =>
          assert (Heq : actual = entries) by congruence; subst actual
        end.
        exists (Returned tt), start. split; first done. by exists mid.
    - intros [[[]|e] [start [Henter Hnext]]].
      + destruct Hnext as (mid & Hmembers & Hleave). eapply Members; eassumption.
      + destruct Hnext as [-> ->]. eapply GuardError; eassumption.
  Qed.
End Graph.

Section ShortCircuit.
  Context {W Id E : Type} `{!EqDecision Id}.
  Variable m : check_model W Id E.
  Variable which : type_test.
  Variable x : Id.

  Lemma stop_at target rest w answer next :
    answer <> Returned false -> effect_at (check m which x target) w answer next ->
    effect_at (check_list m which x (target :: rest)) w answer next.
  Proof.
    intros Hstop Hhead out after. split.
    - intros Hvisit. inversion Hvisit; subst.
      + by apply Hhead.
      + match goal with H : check _ _ _ _ _ (Returned false) _ |- _ =>
          apply Hhead in H as [Hbad _]; congruence end.
    - intros [-> ->]. apply Stop; [by apply Hhead|done].
  Qed.

  Lemma more_at target rest w mid answer next :
    effect_at (check m which x target) w (Returned false) mid ->
    effect_at (check_list m which x rest) mid answer next ->
    effect_at (check_list m which x (target :: rest)) w answer next.
  Proof.
    intros Hhead Htail out after. split.
    - intros Hvisit. inversion Hvisit; subst.
      + match goal with H : check _ _ _ _ _ _ _ |- _ =>
          apply Hhead in H as [Hbad _]; congruence end.
      + match goal with H : check _ _ _ _ _ (Returned false) _ |- _ =>
          apply Hhead in H as [_ ->] end. by apply Htail.
    - intros [-> ->]. apply More with mid; [by apply Hhead|by apply Htail].
  Qed.
End ShortCircuit.
