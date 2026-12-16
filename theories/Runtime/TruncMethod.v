From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods MethodProbe
  BindTarget MethodArithmetic Integral IndexedInteger IndexedResult IntegralMethods.
Require SnakeEyes.Runtime.Metadata.

Definition int_name := Metadata.ascii "__int__"%string.
Definition trunc_name := Metadata.ascii "__trunc__"%string.

Section Truncation.
  Context {W Slot E : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable p : integral_methods W Id E.
  Variable warning : method_target Id -> effect W unit E.
  Variable input : Id -> effect W Id E.
  Local Notation bound := (bind_descriptors methods).
  Local Notation lookup := (find_special (method_attrs methods) trunc_name).
  Local Notation drop := (drop_target methods).
  Implicit Types (x d f tmp y : Id) (w first mid ready after : W).

  (* Shared Python slots may use the direct plan for __int__. No
     __trunc__ lookup on this path, even if the slot raises. *)
  Definition python_int (missing : Id -> W -> E -> W -> Prop) x :=
    invoke_or methods int_name (λ z, reject (missing z)) x [].

  (* The target belongs to the descriptor lookup that preceded the
     warning. Both warning and invocation failures must dispose of it.
     Only then is the successful result classified. *)
  Definition warned_call t :=
    cleanup drop t (chain (warning t) (λ _, invoke_target methods [] t)).
  Definition trunc_ready (_ : Id) t := chain (warned_call t) (truncated p).
  Definition trunc_absent x (err : option E) : effect W Id E :=
    match err with
    | Some e => λ w out after, out = Raised e /\ after = w
    | None => input x
    end.
  Definition other_input := probe_method bound trunc_name trunc_ready trunc_absent.

  Lemma parse_when_absent x w :
    lookup w x = None -> other_input x w = input x w.
  Proof. exact (probe_missing bound trunc_name trunc_ready trunc_absent x w). Qed.

  Lemma descriptor_failure x d w e mid :
    lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs methods) d x) w (Raised e) mid ->
    effect_at (other_input x) w (Raised e) mid.
  Proof.
    intros Hlookup Hget out after.
    exact (probe_at bound trunc_name trunc_ready trunc_absent x w d (Raised e)
      mid Hlookup (bound_error methods d x e w mid Hget) out after).
  Qed.

  Lemma descriptor_success x d f w first :
    lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs methods) d x) w (Returned f) first ->
    forall out after, other_input x w out after <->
      trunc_ready x (Target f None) first out after.
  Proof.
    intros Hlookup Hget.
    exact (probe_at bound trunc_name trunc_ready trunc_absent x w d
      (Returned (Target f None)) first Hlookup (bound_success methods d x f w first Hget)).
  Qed.

  Lemma warning_failure x d f w first e mid after :
    lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs methods) d x) w (Returned f) first ->
    effect_at (warning (Target f None)) first (Raised e) mid ->
    (forall last, drop (Target f None) (Some e) mid last <-> last = after) ->
    effect_at (other_input x) w (Raised e) after.
  Proof.
    intros Hlookup Hget Hwarn Hd out last.
    rewrite (descriptor_success _ _ _ _ _ Hlookup Hget).
    apply chain_error_at. eapply cleanup_at; last exact Hd. by apply chain_error_at.
  Qed.

  Lemma warned_invocation f w first out mid after :
    effect_at (warning (Target f None)) w (Returned tt) first ->
    effect_at (call_function methods f []) first out mid ->
    (forall last, drop (Target f None) (pending out) mid last <-> last = after) ->
    effect_at (warned_call (Target f None)) w out after.
  Proof.
    intros Hwarn Hcall Hd. eapply cleanup_at; last exact Hd.
    eapply chain_success_at; first exact Hwarn. done.
  Qed.

  Lemma call_failure x d f w first ready e mid after :
    lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs methods) d x) w (Returned f) first ->
    effect_at (warning (Target f None)) first (Returned tt) ready ->
    effect_at (call_function methods f []) ready (Raised e) mid ->
    (forall last, drop (Target f None) (Some e) mid last <-> last = after) ->
    effect_at (other_input x) w (Raised e) after.
  Proof.
    intros Hlookup Hget Hwarn Hcall Hd out last.
    rewrite (descriptor_success _ _ _ _ _ Hlookup Hget).
    apply chain_error_at. exact (warned_invocation _ _ _ _ _ _ Hwarn Hcall Hd).
  Qed.

  Lemma validate_after_drop x d f tmp w first ready mid next :
    lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs methods) d x) w (Returned f) first ->
    effect_at (warning (Target f None)) first (Returned tt) ready ->
    effect_at (call_function methods f []) ready (Returned tmp) mid ->
    (forall last, drop (Target f None) None mid last <-> last = next) ->
    forall out after, other_input x w out after <-> truncated p tmp next out after.
  Proof.
    intros Hlookup Hget Hwarn Hcall Hd out after.
    rewrite (descriptor_success _ _ _ _ _ Hlookup Hget).
    exact (chain_at (warned_call (Target f None)) (truncated p) tmp first next
      (warned_invocation _ _ _ _ _ _ Hwarn Hcall Hd) out after).
  Qed.

  Lemma other_returned x w y after :
    other_input x w (Returned y) after ->
    (lookup w x = None /\ input x w (Returned y) after) \/
    exists d f tmp first ready mid next, lookup w x = Some d /\
      descriptor_value (method_attrs methods) d x w (Returned f) first /\
      warning (Target f None) first (Returned tt) ready /\
      call_function methods f [] ready (Returned tmp) mid /\
      drop (Target f None) None mid next /\ truncated p tmp next (Returned y) after.
  Proof.
    unfold other_input, probe_method. cbn [bind_descriptors method_attrs].
    destruct (lookup w x) as [d|] eqn:Hlookup; last by left.
    intros ([t|e] & first & Hget & Hnext); last by destruct Hnext as [Hbad _].
    apply chain_returned in Hget as (f & early & Hget & [He ->]).
    injection He as ->.
    apply chain_returned in Hnext as (tmp & next & [mid [Hinvoke Hd]] & Hfinish).
    apply chain_returned in Hinvoke as ([] & ready & Hwarn & Hcall).
    right. exists d, f, tmp, early, ready, mid, next. done.
  Qed.
End Truncation.
