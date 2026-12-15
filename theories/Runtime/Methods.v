From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes ContextManager Result Effects Length.

(* A call target may carry an implicit leading argument. It can be
   represented by an allocated method object or kept in two registers. *)
Record method_target (Id : Type) := Target {
  method_function : Id;
  leading_argument : option Id
}.
Arguments Target {Id} _ _.
Arguments method_function {Id} _.
Arguments leading_argument {Id} _.

Definition method_arguments {Id} (t : method_target Id) (args : list Id) :=
  match leading_argument t with None => args | Some x => x :: args end.

(* Known instance-side descriptor cases. Owner is the receiver's dynamic
   class, which can differ from the class defining the attribute. *)
Inductive method_kind (Id : Type) :=
| FunctionDescriptor
| StaticDescriptor (wrapped : Id)
| ClassDescriptor (wrapped : Id).
Arguments FunctionDescriptor {Id}.
Arguments StaticDescriptor {Id} _.
Arguments ClassDescriptor {Id} _.

Definition bind_known {Id} (k : method_kind Id) d x owner :=
  match k with
  | FunctionDescriptor => Target d (Some x)
  | StaticDescriptor f => Target f None
  | ClassDescriptor f => Target f (Some owner)
  end.

Section Lookup.
  Context {W Slot E : Type} `{Countable Id}.
  Variable attrs : attribute_model W Id Slot E.

  Definition descriptor_value d x : effect W Id E :=
    λ w out after, match getter (descriptor attrs w d) with
    | None => succeed d w out after
    | Some g => invoke_get attrs g d x w out after
    end.

  Definition find_special key w x :=
    class_field (graph attrs w) (ancestors attrs w) x key.

  Definition bind_special key missing :=
    slot_call (find_special key) missing descriptor_value.

  (* Only the getter route of an ordinary instance read binds the
     class attribute. A shadowing instance value is returned unchanged. *)
  Lemma named_descriptor w x name key d g out after :
    plain_name attrs w x name = Some key ->
    read_route_at attrs w x key = CallGetter d g ->
    generic_get attrs x name w out after <-> descriptor_value d x w out after.
  Proof.
    intros Hname Hroute. rewrite /generic_get Hname Hroute /descriptor_value.
    rewrite /read_route_at /read_field /select_read in Hroute.
    destruct (class_field _ _ _ _) as [obj|]; destruct (field_at _ _ _);
      try discriminate; destruct (getter (descriptor attrs w obj)) as [f|] eqn:Hg;
      destruct (setter (descriptor attrs w obj)); try discriminate;
      injection Hroute as -> ->; by rewrite Hg.
  Qed.
End Lookup.

Section Manager.
  Context {W Slot E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.

  Lemma manager_descriptor which x w out after :
    bind_method model which x w out after <->
    bind_special (methods model) (method_name which) (missing_method model which) x w out after.
  Proof.
    rewrite /bind_method /bind_special. split.
    - destruct (class_field _ _ _ _) as [d|] eqn:Hfield.
      + intros Hget. eapply Dispatch; [exact Hfield|exact Hget].
      + intros (e & -> & Hmissing). eapply Missing; eassumption.
    - intros Hresult. inversion Hresult as [e last Hfield Hmissing|d result last Hfield Hget]; subst;
        rewrite /find_special in Hfield; rewrite Hfield; eauto.
  Qed.
End Manager.

Section Graph.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (t : method_target Id) (k : method_kind Id).

  Definition target_live h t :=
    live h (method_function t) /\
    match leading_argument t with None => True | Some x => live h x end.

  (* A wrapper retains the function it wraps. Extra edges describe
     ownership. The runtime must separately justify the descriptor kind. *)
  Definition descriptor_edges h d k :=
    match k with
    | FunctionDescriptor => live h d
    | StaticDescriptor f | ClassDescriptor f =>
        exists record, object_at h d record /\ f ∈ extra_edges record
    end.

  Lemma bind_known_live h d k x r :
    heap_closed h -> object_at h x r -> descriptor_edges h d k ->
    target_live h (bind_known k d x (class_id r)).
  Proof.
    intros Hclosed Hx Hedges. destruct k as [|f|f]; simpl in Hedges.
    - split; first done. by exists r.
    - destruct Hedges as (record & Hd & Hf). split; last done.
      apply (proj1 (Hclosed _ _ Hd)). by right; right; left.
    - destruct Hedges as (record & Hd & Hf). split.
      + apply (proj1 (Hclosed _ _ Hd)). by right; right; left.
      + apply live_class. eapply class_of_live; eassumption.
  Qed.

  Definition method_record (cls f x : Id) := ObjectRecord cls Ordinary ∅ [f; x].

  Definition represents_target h cls obj t :=
    match leading_argument t with
    | None => obj = method_function t /\ live h obj
    | Some x => object_at h obj (method_record cls (method_function t) x)
    end.

  Lemma represented_live h cls obj t :
    heap_closed h -> represents_target h cls obj t -> target_live h t.
  Proof.
    intros Hclosed. destruct t as [f [x|]].
    - intros Hobj. split; apply (proj1 (Hclosed _ _ Hobj)); right; right; left;
        simpl; set_solver.
    - intros [-> Hobj]. done.
  Qed.

  Lemma method_record_valid h cls f x :
    is_class h cls -> live h f -> live h x -> record_valid h (method_record cls f x).
  Proof.
    intros Hcls Hf Hx. split.
    - intros y [[<-|Hbad]|[(key & Hfield)|[Hedge|Hbad]]]; try contradiction.
      + by apply live_class.
      + rewrite /= lookup_empty in Hfield. discriminate.
      + simpl in Hedge. set_solver.
    - intros y [<-|Hbad]; [done|contradiction].
  Qed.
End Graph.

(* A direct plan is permission to call without constructing a bound
   object. It requires evidence that all lookup effects have been
   accounted for. A getter alone implies no such permission. *)
Record method_model (W Id Slot E : Type) `{Countable Id} := {
  method_attrs : attribute_model W Id Slot E;
  direct_plan : W -> Id -> Id -> option (method_kind Id);
  call_function : Id -> list Id -> effect W Id E;
  drop_target : method_target Id -> option E -> W -> W -> Prop
}.
Arguments method_model _ _ _ _ {_ _}.
Arguments method_attrs {W Id Slot E _ _} _.
Arguments direct_plan {W Id Slot E _ _} _.
Arguments call_function {W Id Slot E _ _} _.
Arguments drop_target {W Id Slot E _ _} _.

Section Calls.
  Context {W Slot E : Type} `{Countable Id}.
  Variable model : method_model W Id Slot E.
  Local Notation attrs := (method_attrs model).

  Definition direct_target d x w :=
    match direct_plan model w d x, graph attrs w !! x with
    | Some k, Some (Some r) => Some (bind_known k d x (class_id r))
    | _, _ => None
    end.

  (* A general getter can raise, update the world, or return an arbitrary
     callable. Never prepend the receiver a second time to its result. *)
  Definition prepare_target d x : effect W (method_target Id) E :=
    λ w, match direct_target d x w with
    | Some t => succeed t w
    | None => chain (descriptor_value attrs d x) (λ f, succeed (Target f None)) w
    end.

  Definition invoke_target args t :=
    call_function model (method_function t) (method_arguments t args).

  Definition selected_call args d x :=
    chain (prepare_target d x) (λ t, cleanup (drop_target model) t (invoke_target args t)).

  Definition special_call key missing args :=
    slot_call (find_special attrs key) missing (selected_call args).

  Lemma selected_success args d x w value after :
    selected_call args d x w (Returned value) after <->
    exists t first mid, prepare_target d x w (Returned t) first /\
      invoke_target args t first (Returned value) mid /\ drop_target model t None mid after.
  Proof.
    rewrite /selected_call chain_returned /cleanup /=.
    split; [intros (t & a & Hresult & b & Hcall & Hdrop)|intros (t & a & b & Hresult & Hcall & Hdrop)];
      eauto 8.
  Qed.

  Lemma binding_failure args d x w e after :
    direct_target d x w = None -> descriptor_value attrs d x w (Raised e) after ->
    selected_call args d x w (Raised e) after.
  Proof.
    intros Hplan Hfailure. apply chain_raised. left.
    rewrite /prepare_target Hplan chain_raised. by left.
  Qed.

  Lemma getter_success args d x w value after :
    direct_target d x w = None ->
    selected_call args d x w (Returned value) after ->
    exists f first mid, descriptor_value attrs d x w (Returned f) first /\
      call_function model f args first (Returned value) mid /\
      drop_target model (Target f None) None mid after.
  Proof.
    intros Hplan Hresult. apply selected_success in Hresult as (t & first & mid & Hget & Hcall & Hdrop).
    rewrite /prepare_target Hplan chain_returned in Hget.
    destruct Hget as (f & ready & Hget & Htarget & ->).
    injection Htarget as ->. by exists f, ready, mid.
  Qed.

  Lemma direct_call args d x w out after t :
    direct_target d x w = Some t ->
    selected_call args d x w out after <->
    cleanup (drop_target model) t (invoke_target args t) w out after.
  Proof.
    intros Hplan. rewrite /selected_call /chain /prepare_target Hplan /succeed.
    split.
    - intros (first & mid & [-> ->] & Hcall). exact Hcall.
    - intros Hcall. exists (Returned t), w. done.
  Qed.

  Variable maximum : Z.
  (* The converter consumes the returned object. It may call __index__,
     signal a negative value or overflow, and run further finalizers. *)
  Variable convert_length : Id -> effect W (length_value maximum) E.

  Definition method_length d x := chain (selected_call [] d x) convert_length.

  Lemma exact_method_length d x w t value n :
    direct_target d x w = Some t ->
    (forall out mid, invoke_target [] t w out mid -> out = Returned value /\ mid = w) ->
    (forall after, drop_target model t None w after -> after = w) ->
    (forall out after, convert_length value w out after -> out = Returned n /\ after = w) ->
    forall out after, method_length d x w out after -> out = Returned n /\ after = w.
  Proof.
    intros Hplan Hcall Hdrop Hconvert out after (result & ready & Hmethod & Hnext).
    apply (direct_call _ _ _ _ _ _ _ Hplan) in Hmethod as (mid & Hinvoke & Hreleased).
    destruct (Hcall _ _ Hinvoke) as [-> ->]. simpl in Hreleased.
    specialize (Hdrop _ Hreleased). subst ready. by apply Hconvert.
  Qed.
End Calls.
