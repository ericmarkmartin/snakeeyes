From Stdlib Require Import ssreflect List ZArith.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Length
  Indexed Collections Sequence SequenceIterator ListConversion MappingOutput FastInput
  ConversionProgram ConversionDispatch HintExample ArrayResize ArrayDrainExample
  ArrayClient ArrayEnd ArrayExecution ArrayOrder ArrayAvailable.
Import ListNotations.

(* Two uses of the same list worker. The first acquisition can fail,
   or return an iterator that is also the method's raw result. A
   diagnostic which itself fails leaves Other pending. *)
Definition opener (err : option obj) (_ : obj) : program world obj obj := λ w,
  (match err with Some e => Raised e | None => Returned Iterator end,w).
Definition matches (e : obj) := match e with TypeFault => true | _ => false end.
Definition detail : fast_diagnostic world obj := λ _ _ w, (Other,w).

(* A release callback on Value produces another occurrence before the
   list is built. On failure it instead retains the pending exception. *)
Definition prefix w := World (Source :: input w) (output w) (retained w) (events w).
Definition release x err w :=
  match x,err with
  | Value,None => prefix w
  | Value,Some e => saved [e] w
  | _,_ => w
  end.

Definition plan f n err := ConversionProgram (opener err) matches
  (λ _, evaluate f n ListPayload) release.

Definition method (responses : projection -> api_result obj obj) : method_program world obj obj :=
  MethodProgram (λ what _ w, (responses what,w)) (λ _ _ _ _ w, (Other,w)).
Definition overrides what : api_result obj obj :=
  match what with
  | Keys => Returned Iterator
  | Values => Returned Value
  | Items => Returned Target
  end.

Section Profile.
  Variable base : collection_model world obj obj.
  Local Notation plain := (exact_array (observer base)).

  Definition sequence (ops : sequence_ops world obj obj) : sequence_ops world obj obj := {|
    has_slot := has_slot ops;
    features := features ops;
    apply_sequence := apply_sequence ops;
    exact := plain;
    acquire := acquire ops;
    type_error := type_error ops;
    replace_error := replace_error ops;
    to_list_and_release := to_list_and_release ops
  |}.

  Lemma final_shape f n err : shaped (plan f n err) (plain ListPayload).
  Proof.
    intros it w y mid Hrun.
    have Hstep : collect_iterator (protocol f n) ListPayload it w (Returned y) mid.
    { by apply executed. }
    have Hexact := exact_result base _ _ _ _ _ _ _ Hstep.
    by destruct it.
  Qed.

  Definition project f n err responses :=
    mapping_model (plan f n err) (method responses) (observer base).
  Definition mapping_answer f n err responses :=
    method_run (plan f n err) (method responses) (plain ListPayload).

  Lemma projection_at f n err responses what x w :
    let r := mapping_answer f n err responses what x w in
    exact_dict base w x = false ->
    effect_at (collect_call (project f n err responses) (Project Mapping what) x) w r.1 r.2.
  Proof.
    intros r Hother.
    exact (mapping_at (plan f n err) (method responses) (observer base) what x w Hother (final_shape _ _ _)).
  Qed.

  (* The raw object and both iterators have the same identity. *)
  Lemma aliased f n xs :
    mapping_answer f n None overrides Keys Source (start xs) =
    evaluate f n ListPayload (start xs).
  Proof. symmetry. exact (surjective_pairing (evaluate f n ListPayload (start xs))). Qed.

  Lemma reentered f n xs :
    mapping_answer f n None overrides Values Source (start xs) =
    evaluate f n ListPayload (start (Source :: xs)).
  Proof. symmetry. exact (surjective_pairing (evaluate f n ListPayload (start (Source :: xs)))). Qed.

  Lemma explained f n xs :
    mapping_answer f n (Some TypeFault) overrides Values Source (start xs) =
    (Raised Other,saved [Other] (start xs)).
  Proof. reflexivity. Qed.

  Lemma method_error f n err what w :
    mapping_answer f n err (λ _, Raised TypeFault) what Source w = (Raised TypeFault,w).
  Proof. reflexivity. Qed.

  Lemma existing_list f n err w :
    plain ListPayload w Target = true ->
    mapping_answer f n err overrides Items Source w = (Returned Target,w).
  Proof.
    intros H. rewrite /mapping_answer /method_run /bind.
    cbn [method lookup_call overrides].
    by rewrite H.
  Qed.

  Variable ops : sequence_ops world obj obj.
  Definition fast_profile f n err := fast_model (plan f n err) (sequence ops) detail.
  Definition fast_answer f n err := fast_run (plan f n err) (sequence ops) detail.

  Lemma fast_at f n err x msg :
    implements (fast (fast_profile f n err) x msg) (fast_answer f n err x msg).
  Proof. exact (fast_ok (plan f n err) (sequence ops) detail x msg (final_shape f n err)). Qed.

  Lemma borrowed f n msg xs :
    fast_answer f n None Source msg (start xs) = evaluate f n ListPayload (start xs).
  Proof. symmetry. exact (surjective_pairing (evaluate f n ListPayload (start xs))). Qed.

  Lemma initial_error f n msg xs e :
    fast_answer f n (Some e) Source msg (start xs) =
    (Raised (if matches e then Other else e),start xs).
  Proof. by destruct e. Qed.

  Lemma exact_identity f n err x msg w :
    plain ListPayload w x = true \/ plain TuplePayload w x = true ->
    fast_answer f n err x msg w = (Returned x,w).
  Proof.
    intros H. rewrite /fast_answer /fast_run.
    have Hfast : fast_input (sequence ops) w x = true.
    { by apply Bool.orb_true_iff. }
    by rewrite Hfast.
  Qed.
End Profile.
