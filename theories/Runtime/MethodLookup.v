From Stdlib Require Import ssreflect ZArith.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Attributes Methods
  Lookup VectorCall.

(* Lookup for a named call can return a callable still expecting self.
   The bit belongs to the lookup, not to the identity of the callable.
   The same function can also come from an instance field. *)
Inductive method_source (Id : Type) :=
| UseAttribute
| UseGeneric
| UseProjected (f : Id) (unbound : bool)
| UseOpaque.
Arguments UseAttribute {Id}.
Arguments UseGeneric {Id}.
Arguments UseProjected {Id} _ _.
Arguments UseOpaque {Id}.

Record method_lookup (W Id E : Type) := MethodLookup {
  ordinary_access : W -> Id -> Id -> bool;
  direct_descriptor : W -> Id -> bool;
  attribute_access : Id -> Id -> effect W Id E;
  opaque_method : Id -> Id -> effect W (Id * bool) E
}.
Arguments ordinary_access {W Id E} _.
Arguments direct_descriptor {W Id E} _.
Arguments attribute_access {W Id E} _.
Arguments opaque_method {W Id E} _.

Definition attribute_access_from {W Id E} (lookups : lookup_model W Id E) :=
  get lookups Attribute.

Definition as_bound {W Id E} (action : effect W Id E) :=
  chain action (λ f, succeed (f,false)).

Lemma as_bound_exact {W Id E} (action : effect W Id E) w out after :
  as_bound action w out after <->
    match out with
    | Returned (f,b) => b = false ∧ action w (Returned f) after
    | Raised e => action w (Raised e) after
    end.
Proof.
  destruct out as [[f b]|e].
  - rewrite /as_bound chain_returned. split.
    + intros (g & mid & Hcall & Heq & ->). by injection Heq as -> ->.
    + intros [-> Hcall]. by exists f, after.
  - rewrite /as_bound chain_raised. split; last by left.
    by intros [Hcall|(f & mid & Hcall & Hbad & _)]; last discriminate.
Qed.

Section Lookup.
  Context `{Countable Id} {W Slot E : Type}.
  Variable attrs : attribute_model W Id Slot E.
  Variable model : method_lookup W Id E.

  (* A projected name certifies that class readiness and dictionary
     probing are pure. Opaque lookup can run code or fail during those
     steps. An overridden getattribute or a non-exact name instead uses
     ordinary attribute access and never supplies an implicit receiver. *)
  Definition lookup_source x name w :=
    if ordinary_access model w x name then UseAttribute else
    match plain_name attrs w x name with
    | None => UseOpaque
    | Some key =>
        match class_field (graph attrs w) (ancestors attrs w) x key with
        | Some d =>
            if direct_descriptor model w d then
              match field_at (graph attrs w) x key with
              | Some y => UseProjected y false
              | None => UseProjected d true
              end
            else UseGeneric
        | None => UseGeneric
        end
    end.

  Definition lookup_method_step (source : method_source Id) x name :=
    match source with
    | UseAttribute => as_bound (attribute_access model x name)
    | UseGeneric => as_bound (generic_get attrs x name)
    | UseProjected f b => succeed (f,b)
    | UseOpaque => opaque_method model x name
    end.

  Definition get_method x name : effect W (Id * bool) E :=
    λ w, lookup_method_step (lookup_source x name w) x name w.

  Lemma ordinary_method x name w out after :
    ordinary_access model w x name = true ->
    get_method x name w out after <-> as_bound (attribute_access model x name) w out after.
  Proof. intros Hordinary. by rewrite /get_method /lookup_source Hordinary. Qed.

  Lemma generic_method x name w out after :
    lookup_source x name w = UseGeneric ->
    get_method x name w out after <-> as_bound (generic_get attrs x name) w out after.
  Proof. intros Hgeneric. by rewrite /get_method Hgeneric. Qed.

  Lemma projected_method x name w f b :
    lookup_source x name w = UseProjected f b ->
    effect_at (get_method x name) w (Returned (f,b)) w.
  Proof. intros Hprojected out after. by rewrite /get_method Hprojected. Qed.

  Lemma projected_live x name w f b :
    heap_closed (graph attrs w) -> lookup_source x name w = UseProjected f b ->
    live (graph attrs w) f.
  Proof.
    intros Hheap. rewrite /lookup_source.
    destruct (ordinary_access model w x name); first discriminate.
    destruct (plain_name attrs w x name) as [key|]; last discriminate.
    destruct (class_field _ _ _ _) as [d|] eqn:Hclass; last discriminate.
    destruct (direct_descriptor model w d); last discriminate.
    destruct (field_at _ _ _) as [y|] eqn:Hinstance; intros [= <- <-].
    - by eapply field_at_live; eassumption.
    - by eapply class_field_live; eassumption.
  Qed.

  Lemma method_descriptor x name w key f :
    ordinary_access model w x name = false ->
    plain_name attrs w x name = Some key ->
    class_field (graph attrs w) (ancestors attrs w) x key = Some f ->
    direct_descriptor model w f = true ->
    lookup_source x name w = match field_at (graph attrs w) x key with
      | Some y => UseProjected y false | None => UseProjected f true end.
  Proof. intros Haccess Hkey Hclass Hdirect.
    by rewrite /lookup_source Haccess Hkey Hclass Hdirect. Qed.
End Lookup.

Section Installation.
  Context `{Countable Id} {W Key Slot E : Type}.
  Variable base : vector_model W Id Key Slot E.
  Variable model : method_lookup W Id E.

  Definition install_method_lookup : vector_model W Id Key Slot E := {|
    calls := calls base;
    methods := methods base;
    name_key := name_key base;
    lookup_method := get_method (method_attrs (methods base)) model;
    keyword_call := keyword_call base
  |}.

  Lemma lookup_preserves_direct : direct install_method_lookup = direct base.
  Proof. done. Qed.

  Lemma projected_forward name x w f b a out after :
    lookup_source (method_attrs (methods base)) model x name w = UseProjected f b ->
    method install_method_lookup name x a w out after <-> forward base x a (f,b) w out after.
  Proof.
    intros Hchoice. exact (chain_at _ (forward base x a) _ _ _
      (projected_method _ _ _ _ _ _ _ Hchoice) out after).
  Qed.
End Installation.
