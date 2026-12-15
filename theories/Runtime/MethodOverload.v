From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects Lookup Calls.

(* For shared numeric slots CPython checks whether the reflected
   method was overridden. These are ordinary lookups on the classes.
   Accessing a class attribute may itself run user code. *)
Record overload_model (W Id E : Type) := OverloadModel {
  read_class_operator : list Z -> Id -> effect W (option Id) E;
  method_comparison : comparison_model W Id E;
  release_method : Id -> option E -> W -> W -> Prop
}.
Arguments read_class_operator {W Id E} _.
Arguments method_comparison {W Id E} _.
Arguments release_method {W Id E} _.

Section ClassRead.
  Context `{Countable Id} {W Slot E : Type}.
  Variable attrs : attribute_model W Id Slot E.
  Variable lookups : lookup_model W Id E.
  Variable interned : list Z -> Id.

  Definition class_operator key x : effect W (option Id) E :=
    λ w out after, exists d, object_at (graph attrs w) x d /\
      optional_lookup lookups Attribute (class_id d) (interned key) w out after.

  Lemma class_operator_exact key x w d out after :
    object_at (graph attrs w) x d ->
    class_operator key x w out after <->
    optional_lookup lookups Attribute (class_id d) (interned key) w out after.
  Proof.
    intros Hx. split; last by intros Hread; exists d.
    intros (other & Hother & Hread). rewrite /object_at Hx in Hother. by injection Hother as <-.
  Qed.
End ClassRead.

Section Overload.
  Context {W Id E : Type}.
  Variable model : overload_model W Id E.
  Variable key : list Z.
  Variable x y : Id.
  Local Notation read := (read_class_operator model key).
  Local Notation compare := (compare_bool (method_comparison model) Unequal).
  Local Notation drop := (release_method model).

  Definition compare_left right (left : option Id) :=
    match left with
    | None => succeed true
    | Some obj => cleanup drop obj (compare obj right)
    end.

  Definition found_right (right : option Id) :=
    match right with
    | None => succeed false
    | Some obj => cleanup drop obj (chain (read x) (compare_left obj))
    end.

  Definition overloaded := chain (read y) found_right.

  Inductive overload_trace (w : W) : api_result bool E -> W -> Prop :=
  | ReadRightError e after :
      read y w (Raised e) after -> overload_trace w (Raised e) after
  | AbsentRight after :
      read y w (Returned None) after -> overload_trace w (Returned false) after
  | ReadLeftError right first e mid after :
      read y w (Returned (Some right)) first -> read x first (Raised e) mid ->
      drop right (Some e) mid after -> overload_trace w (Raised e) after
  | OnlyRight right first mid after :
      read y w (Returned (Some right)) first -> read x first (Returned None) mid ->
      drop right None mid after -> overload_trace w (Returned true) after
  | CompareMethods right first left second out mid last after :
      read y w (Returned (Some right)) first -> read x first (Returned (Some left)) second ->
      compare left right second out mid -> drop left (pending out) mid last ->
      drop right (pending out) last after -> overload_trace w out after.

  Lemma overload_exact w out after :
    overloaded w out after <-> overload_trace w out after.
  Proof.
    rewrite /overloaded /chain /found_right /compare_left /cleanup /chain. split.
    - intros ([[right|]|e] & first & Hright & Hnext).
      + destruct Hnext as (last & ([[left|]|e] & second & Hleft & Hcall) & Hdrop).
        * destruct Hcall as (mid & Hcompare & Hfinish). by eapply CompareMethods; eassumption.
        * destruct Hcall as [-> ->]. by eapply OnlyRight; eassumption.
        * destruct Hcall as [-> ->]. by eapply ReadLeftError; eassumption.
      + destruct Hnext as [-> ->]. by apply AbsentRight.
      + destruct Hnext as [-> ->]. by apply ReadRightError.
    - intros Htrace. destruct Htrace as
        [e final Hright|final Hright|right first e mid final Hright Hleft Hdrop|
         right first mid final Hright Hleft Hdrop|
         right first left second result mid last final Hright Hleft Hcompare Hfinish Hdrop].
      + by exists (Raised e), final.
      + by exists (Returned None), final.
      + exists (Returned (Some right)), first. split; first done.
        exists mid. split; last done. by exists (Raised e), mid.
      + exists (Returned (Some right)), first. split; first done.
        exists mid. split; last done. by exists (Returned None), mid.
      + exists (Returned (Some right)), first. split; first done.
        exists last. split; last done. exists (Returned (Some left)), second.
        split; first done. by exists mid.
  Qed.

  Lemma overloaded_alias w obj first second mid after :
    read y w (Returned (Some obj)) first -> read x first (Returned (Some obj)) second ->
    identical (method_comparison model) obj obj = true ->
    drop obj None second mid -> drop obj None mid after ->
    overloaded w (Returned false) after.
  Proof.
    intros Hright Hleft Hsame Hfirst Hsecond. apply overload_exact.
    eapply (CompareMethods w obj first obj second _ second mid); try done.
    by rewrite /compare_bool /identity_result Hsame.
  Qed.
End Overload.
