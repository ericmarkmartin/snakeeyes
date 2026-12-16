From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Floating Conversion
  FloatMethods.

Section Dispatch.
  Context {W O E D : Type}.
  Variable p : float_methods W O E D.
  Variable parse : O -> effect W O E.
  Local Notation fp := (arithmetic p).
  Local Notation payload := (float_payload fp).
  Local Notation f := (flags p).
  Local Notation box := (boxed p).
  Implicit Types (w mid after : W) (x y : O) (d : D).

  Definition route x w := conversion_path AsFloat (f w x).

  (* PyFloat_AsDouble bypasses overrides on all float instances.
     A non-number cannot use the string parser in this API. *)
  Definition convert_double x : effect W D E := fun w =>
    if f w x HasFloat then slot_double p x w else
    if f w x HasIndex then index_double p x w else
    reject (invalid_real p x) w.
  Definition number_double x : effect W D E := fun w =>
    if has_float p w x then read p x w else convert_double x w.

  (* PyNumber_Float bypasses overrides only on an exact float. The
     no-slot case still handles a native subclass with no nb_float. *)
  Definition fallback x : effect W O E := fun w =>
    if has_float p w x then chain (read p x) box w else parse x w.
  Definition number_float x : effect W O E := fun w =>
    if exact p w x then succeed x w else
    if f w x HasFloat then slot_float p x w else
    if f w x HasIndex then chain (index_double p x) box w else fallback x w.

  Lemma exact_identity x w :
    exact p w x = true -> effect_at (number_float x) w (Returned x) w.
  Proof. intros He out after. by rewrite /number_float He. Qed.

  Lemma float_priority x w :
    exact p w x = false -> f w x HasFloat = true ->
    number_float x w = slot_float p x w.
  Proof. intros He Hf. by rewrite /number_float He Hf. Qed.

  Lemma double_priority x w d :
    payload w x = Some d -> effect_at (number_double x) w (Returned d) w.
  Proof.
    intros H out after. rewrite /number_double /has_float H.
    exact (read_at p _ _ _ H out after).
  Qed.

  Theorem subclass_dispatch x w d :
    payload w x = Some d -> exact p w x = false -> f w x HasFloat = true ->
    effect_at (number_double x) w (Returned d) w /\ number_float x w = slot_float p x w.
  Proof. intros Hd He Hf. split; [by apply double_priority|by apply float_priority]. Qed.

  Lemma nonfloat_dispatch x w :
    payload w x = None -> exact p w x = false -> f w x HasFloat = true ->
    number_double x w = slot_double p x w /\ number_float x w = slot_float p x w.
  Proof.
    intros Hnone He Hslot. split; last by apply float_priority.
    by rewrite /number_double /has_float Hnone /convert_double Hslot.
  Qed.

  Lemma index_route x w :
    route x w = IndexMethod ->
    number_float x w = chain (index_double p x) box w.
  Proof.
    rewrite /route /number_float /exact /=.
    by destruct (f w x ExactFloat), (f w x HasFloat), (f w x HasIndex).
  Qed.

  Lemma no_slot x w :
    route x w = OtherInput -> number_float x w = fallback x w.
  Proof.
    rewrite /route /number_float /exact /=.
    by destruct (f w x ExactFloat), (f w x HasFloat), (f w x HasIndex).
  Qed.

  Theorem parse_route x w :
    route x w = OtherInput -> payload w x = None ->
    number_float x w = parse x w /\
    number_double x w = reject (invalid_real p x) w.
  Proof.
    intros Hr Hnone. rewrite (no_slot x w Hr) /fallback /number_double /has_float Hnone.
    rewrite /convert_double. rewrite /route /= in Hr.
    by destruct (f w x ExactFloat), (f w x HasFloat), (f w x HasIndex).
  Qed.

  Theorem copy_route x w d :
    route x w = OtherInput -> payload w x = Some d ->
    forall out after, number_float x w out after <-> box d w out after.
  Proof.
    intros Hr Hx out after. rewrite (no_slot _ _ Hr) /fallback /has_float Hx.
    exact (chain_at _ _ _ _ _ (read_at p _ _ _ Hx) out after).
  Qed.

  Definition exact_value w y := exact p w y = true /\ exists d, payload w y = Some d.
  Definition exact_boxes :=
    forall d w y after, box d w (Returned y) after -> exact p after y = true.
  Definition exact_inputs := forall x w y after,
    route x w = OtherInput -> payload w x = None ->
    parse x w (Returned y) after -> exact_value after y.

  Lemma payload_at w x :
    exact_payload p -> exact p w x = true -> exact_value w x.
  Proof.
    intros Hp He. split; first done. have H := Hp _ _ He.
    unfold has_float in H. destruct (payload w x); last done. by eexists.
  Qed.

  Lemma boxed_after (first : effect W D E) w y after :
    exact_boxes -> chain first box w (Returned y) after ->
    exact_value after y.
  Proof.
    intros Hbox H. apply chain_returned in H as (a & mid & _ & Hb).
    split; first exact (Hbox _ _ _ _ Hb). exists a. exact (proj2 Hb).
  Qed.

  Lemma slot_result x w y after :
    exact_payload p -> exact_boxes ->
    slot_float p x w (Returned y) after -> exact_value after y.
  Proof.
    intros Hp Hb H. apply chain_returned in H as (tmp & mid & _ & Hnext).
    unfold finish_float in Hnext. destruct (exact p mid tmp) eqn:He.
    - destruct Hnext as [[= ->] ->]. by apply payload_at.
    - exact (boxed_after _ _ _ _ Hb Hnext).
  Qed.

  Theorem exact_or_parsed x w y after :
    exact_payload p -> exact_boxes ->
    number_float x w (Returned y) after ->
    exact_value after y \/ (route x w = OtherInput /\ payload w x = None /\
      parse x w (Returned y) after).
  Proof.
    intros Hp Hb. rewrite /number_float /route /= -/(exact p w x).
    destruct (exact p w x) eqn:He.
    - intros [[= ->] ->]. left. by apply payload_at.
    - destruct (f w x HasFloat).
      + intros H. left. exact (slot_result _ _ _ _ Hp Hb H).
      + destruct (f w x HasIndex).
        * intros H. left. exact (boxed_after _ _ _ _ Hb H).
        * rewrite /fallback /has_float. destruct (payload w x).
          -- intros H. left. exact (boxed_after _ _ _ _ Hb H).
          -- by right.
  Qed.

  Definition double_covered := forall x w out after, payload w x = None ->
    convert_double x w out after -> convert_float fp x w out after.

  Lemma project_double :
    double_covered -> forall x w out after,
    number_double x w out after -> extract fp FloatValue x w out after.
  Proof.
    intros Hcover x w out after. cbn [extract]. unfold as_double.
    destruct (payload w x) as [d|] eqn:Hp.
    - by apply (double_priority _ _ _ Hp).
    - rewrite /number_double /has_float Hp. by apply Hcover.
  Qed.

  Variable old : conversion_model W O E.
  Record projects_float x w : Prop := {
    same_route : conversion_path AsFloat (feature old w x) = route x w;
    route_covers : route x w <> AlreadyExact -> forall out after,
      number_float x w out after -> convert old AsFloat (route x w) x w out after;
    exact_visible : forall y after, number_float x w (Returned y) after ->
      exact_value after y -> feature old after y ExactFloat = true
  }.

  Theorem project_float :
    exact_payload p -> exact_boxes -> exact_inputs ->
    forall x w, projects_float x w -> forall out after,
      number_float x w out after -> convert_call old AsFloat x w out after.
  Proof.
    intros Hp Hb Hi x w [Hroute Hcover Hvisible] out after H.
    have Hex : match out with
      | Returned y => feature old after y ExactFloat = true | Raised _ => True end.
    { destruct out as [y|e]; last done. apply Hvisible; first done.
      destruct (exact_or_parsed _ _ _ _ Hp Hb H) as [He|[Hr [Hnone Hparse]]]; first done.
      exact (Hi _ _ _ _ Hr Hnone Hparse). }
    rewrite /convert_call Hroute. destruct (route x w) eqn:Hr.
    { rewrite /route /= in Hr. rewrite /number_float /exact in H.
      destruct (f w x ExactFloat); first done.
      by destruct (f w x HasFloat), (f w x HasIndex). }
    all: split; [apply Hcover; done|destruct out; exact Hex].
  Qed.
End Dispatch.
