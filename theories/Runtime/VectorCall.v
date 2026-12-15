From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Objects Attributes Methods Calls VectorArguments.

Inductive vector_entry := FunctionEntry | MethodEntry.

(* The receiver is present at the start of a method's positional list.
   Lookup may return an unbound descriptor or an already bound callable.
   In the latter case only the tail is passed on to that callable. *)
Definition selected_target {Id} (x : Id) (found : Id * bool) :=
  Target found.1 (if found.2 then Some x else None).

Record vector_model (W Id Key Slot E : Type) `{Countable Id} := VectorModel {
  calls : call_model W Id E;
  methods : method_model W Id Slot E;
  name_key : W -> Id -> option Key;
  lookup_method : Id -> Id -> effect W (Id * bool) E;
  keyword_call : Id -> vector_args Id -> effect W Id E
}.
Arguments vector_model _ _ _ _ _ {_ _}.
Arguments calls {W Id Key Slot E _ _} _.
Arguments methods {W Id Key Slot E _ _} _.
Arguments name_key {W Id Key Slot E _ _} _.
Arguments lookup_method {W Id Key Slot E _ _} _.
Arguments keyword_call {W Id Key Slot E _ _} _.

Section Dispatch.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable m : vector_model W Id Key Slot E.
  Implicit Types (w : W) (f name x : Id) (a : vector_args Id).
  Definition heap_of := graph (method_attrs (methods m)).

  Definition ready kind w f names a :=
    valid_vector (name_key m w) (heap_of w) names a /\
    match kind with
    | FunctionEntry => True
    | MethodEntry => is_text (calls m) w f /\ vector_positional a ≠ []
    end.

  (* The positional call and lookup machinery remains shared with
     Methods. Slot fallback, argument allocation and callback effects
     belong to the invocation. No successful call to a noncallable. *)
  Definition direct f a : effect W Id E :=
    λ w out after, vector_function (methods m) (keyword_call m) f a w out after /\
        match out with Returned _ => dispatch (calls m) w f ≠ NotCallable | Raised _ => True end.

  Definition forward x a found :=
    let t := selected_target x found in
    cleanup (drop_target (methods m)) t (direct (method_function t) (method_vector t a)).

  Definition method name x a : effect W Id E :=
    chain (lookup_method m x name) (forward x a).

  Definition perform kind f a : effect W Id E :=
    match kind with
    | FunctionEntry => direct f a
    | MethodEntry =>
        match vector_positional a with
        | [] => λ _ _ _, False
        | x :: tail => method f x (VectorArgs tail (vector_keywords a))
        end
    end.

  Lemma failed_lookup name x a w e after :
    lookup_method m x name w (Raised e) after ->
    method name x a w (Raised e) after.
  Proof. intros Hlookup. apply chain_raised. by left. Qed.

  Lemma known_target name x a w f (unbound : bool) mid out after :
    lookup_method m x name w (Returned (f, unbound)) mid ->
    (forall r s, lookup_method m x name w r s -> r = Returned (f, unbound) /\ s = mid) ->
    method name x a w out after <->
    exists last, direct f (if unbound then VectorArgs (x :: vector_positional a)
                             (vector_keywords a) else a) mid out last /\
      drop_target (methods m) (selected_target x (f, unbound)) (pending out) last after.
  Proof.
    intros Hlookup Hdet. destruct a as [pos kws], unbound; split.
    all: try (intros (r & s & Hget & Hrest); destruct (Hdet _ _ Hget) as [-> ->]; exact Hrest).
    all: intros Hstep; eexists _,_; split; [exact Hlookup|exact Hstep].
  Qed.

  Lemma success_distinguishes_route f a w y after :
    direct f a w (Returned y) after ->
    dispatch (calls m) w f = VectorCall \/ dispatch (calls m) w f = CallSlot.
  Proof. intros [_ Hroute]. destruct (dispatch (calls m) w f); tauto. Qed.

  Lemma positional_forward x args f b w out after :
    let t := selected_target x (f,b) in
    forward x (VectorArgs args []) (f,b) w out after ->
    cleanup (drop_target (methods m)) t (invoke_target (methods m) args t) w out after.
  Proof.
    intros t (s & [Hcall _] & Hdrop). exists s. split; last done.
    exact Hcall.
  Qed.

  Lemma single_ready w f x :
    live (heap_of w) x -> ready FunctionEntry w f None (VectorArgs [x] []).
  Proof.
    intros Hx. split; last done. apply valid_without_names.
    split; first done. constructor; [done|constructor].
  Qed.

  Lemma zero_method_ready w name x :
    is_text (calls m) w name -> live (heap_of w) x ->
    ready MethodEntry w name None (VectorArgs [x] []).
  Proof. intros Hname Hx. split; [exact (proj1 (single_ready _ name _ Hx))|done]. Qed.
End Dispatch.
