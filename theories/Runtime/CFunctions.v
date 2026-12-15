From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Calls Objects MethodDef.

(* A static method retains its stored self even though the callback
   and the public accessor receive no self argument. *)
Record builtin (O Fn : Type) := Builtin {
  definition : method_def Fn;
  stored_self : option O;
  module_value : option O;
  defining_class : option O
}.
Arguments Builtin {O Fn} _ _ _ _.
Arguments definition {O Fn} _.
Arguments stored_self {O Fn} _.
Arguments module_value {O Fn} _.
Arguments defining_class {O Fn} _.

Definition exposed_self {O Fn} (b : builtin O Fn) :=
  if static_method (method_flags (definition b)) then None else stored_self b.

Definition callback_code {O Fn} (b : builtin O Fn) := method_code (definition b).
Definition flags {O Fn} (b : builtin O Fn) := method_flags (definition b).

Record function_model (W O Fn E : Type) := FunctionModel {
  inspect : W -> O -> option (builtin O Fn);
  class_object : W -> O -> Prop;
  allocate : builtin O Fn -> convention -> effect W O E;
  invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop;
  wrong_type : O -> W -> E -> W -> Prop
}.
Arguments FunctionModel {W O Fn E} _ _ _ _ _.
Arguments inspect {W O Fn E} _.
Arguments class_object {W O Fn E} _.
Arguments allocate {W O Fn E} _.
Arguments invalid {W O Fn E} _.
Arguments wrong_type {W O Fn E} _.

Section Functions.
  Context {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Implicit Types (d : method_def Fn) (b : builtin O Fn) (self module cls : option O).

  Definition create d self module cls : effect W O E :=
    let b := Builtin d self module cls in
    match check_method d cls with
    | Rejected why => reject (invalid m d why)
    | Accepted c => λ w out after, allocate m b c w out after /\
        match out with
        | Returned f => inspect m after f = Some b
        | Raised _ => True
        end
    end.

  Definition get {T} (project : builtin O Fn -> T) f : effect W T E :=
    λ w, match inspect m w f with
    | Some b => succeed (project b) w
    | None => reject (wrong_type m f) w
    end.

  Lemma created d self module cls w f after :
    create d self module cls w (Returned f) after ->
    inspect m after f = Some (Builtin d self module cls) /\
    exists c, check_method d cls = Accepted c /\
      allocate m (Builtin d self module cls) c w (Returned f) after.
  Proof.
    unfold create. destruct (check_method d cls) as [c|why].
    - intros [Halloc Hinspect]. split; first done. by exists c.
    - by intros [e [[=] _]].
  Qed.

  Lemma get_known {T} (project : builtin O Fn -> T) w f b :
    inspect m w f = Some b ->
    get project f w = succeed (project b) w.
  Proof. intros Hview. by rewrite /get Hview. Qed.

  Lemma get_after_create {T} (project : builtin O Fn -> T) d self module cls w f after :
    create d self module cls w (Returned f) after ->
    get project f after = succeed (project (Builtin d self module cls)) after.
  Proof. intros Hnew. apply get_known. by apply (created _ _ _ _ _ _ _ Hnew). Qed.

  Lemma wrong_receiver {T} (project : builtin O Fn -> T) w f :
    inspect m w f = None ->
    get project f w = reject (wrong_type m f) w.
  Proof. intros Hnone. by rewrite /get Hnone. Qed.

  Lemma get_static_self w f b :
    inspect m w f = Some b -> static_method (flags b) = true ->
    get exposed_self f w (Returned None) w.
  Proof.
    intros Hview Hstatic. rewrite (get_known _ _ _ _ Hview) /exposed_self.
    by rewrite /flags in Hstatic; rewrite Hstatic.
  Qed.
End Functions.

Definition references {O Fn} (b : builtin O Fn) : list O :=
  omap id [defining_class b; stored_self b; module_value b].

Definition as_record {O Fn} (cls : O) (b : builtin O Fn) :=
  ObjectRecord cls Ordinary ∅ (references b).

Section Heap.
  Context {Fn : Type} `{Countable Id}.
  Implicit Types (h : object_heap Id) (b : builtin Id Fn) (x cls : Id).

  Lemma function_valid h cls b :
    is_class h cls -> Forall (live h) (references b) ->
    record_valid h (as_record cls b).
  Proof.
    intros Hclass Hlive. split.
    - intros y [[Heq|[]]|[[key Hlookup]|[Hy|[]]]].
      + simpl in Heq. subst. by apply live_class.
      + by rewrite /as_record /= lookup_empty in Hlookup.
      + by eapply Forall_forall.
    - intros y [Heq|[]]. by simpl in Heq; subst.
  Qed.

  Lemma exposed_stored b x : exposed_self b = Some x -> x ∈ references b.
  Proof.
    destruct b as [d self value cls]. unfold exposed_self. simpl.
    destruct (static_method _); first done. intros ->.
    destruct cls, value; simpl; set_solver.
  Qed.

  Lemma borrowed_self h f cls b x :
    heap_closed h -> object_at h f (as_record cls b) ->
    exposed_self b = Some x -> live h x.
  Proof.
    intros Hclosed Hf Hself. apply (proj1 (Hclosed _ _ Hf)).
    right; right; left. by apply exposed_stored.
  Qed.
End Heap.
