From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Conversion Integral
  MethodIndex IndexedInteger IndexedResult.
From SnakeEyes.Runtime Require Import Methods TruncMethod IntegralMethods.

Section Dispatch.
  Context {W O E : Type}.
  Variable p : integral_methods W O E.
  Variable other : O -> effect W O E.
  Local Notation m := (indices p).
  Local Notation ints := (base m).
  Implicit Types (x y : O) (w after : W).

  Definition long_route x w := conversion_path AsLong (flags p w x).
  Definition number_long x : effect W O E := λ w,
    if flags p w x ExactInt then succeed x w else
    if flags p w x HasInt then int_method p x w else
    if flags p w x HasIndex then public_index m x w else other x w.

  Lemma long_exact x w :
    flags p w x ExactInt = true -> effect_at (number_long x) w (Returned x) w.
  Proof. intros He out after. by rewrite /number_long He. Qed.

  Lemma long_int x w :
    flags p w x ExactInt = false -> flags p w x HasInt = true ->
    number_long x w = int_method p x w.
  Proof. intros He Hi. by rewrite /number_long He Hi. Qed.

  Lemma long_index x w :
    flags p w x ExactInt = false -> flags p w x HasInt = false ->
    flags p w x HasIndex = true -> number_long x w = public_index m x w.
  Proof. intros He Hi Hj. by rewrite /number_long He Hi Hj. Qed.

  Lemma long_other x w :
    long_route x w = OtherInput -> number_long x w = other x w.
  Proof.
    rewrite /long_route /number_long /=. destruct (flags p w x ExactInt),
      (flags p w x HasInt), (flags p w x HasIndex); done.
  Qed.

  Definition exact_result w y :=
    exact_integer ints w y /\ exists n, integer_payload ints w y = Some n.
  Definition exact_flags := forall w x, flags p w x ExactInt = true -> exact_result w x.

  (* The numerical paths guarantee an exact integer. A runtime using
     an external decimal helper may not have that property on every
     successful parse. Keep evidence for the other routes local. *)
  Lemma long_returned x w y after :
    exact_flags -> acquired_payload m -> preserves_copy m ->
    number_long x w (Returned y) after ->
    exact_result after y \/
      (long_route x w = OtherInput /\ other x w (Returned y) after).
  Proof.
    intros Hflag Ha Hcopy. rewrite /number_long /long_route /=.
    destruct (flags p w x ExactInt) eqn:He.
    - intros [[= ->] ->]. left. by apply Hflag.
    - destruct (flags p w x HasInt).
      + intros H. left. exact (int_exact p _ _ _ _ Hcopy H).
      + destruct (flags p w x HasIndex); last by right.
        intros H. destruct (index_value_exact m x w y after Ha Hcopy H)
          as [Hex (tmp & n & mid & _ & Hn)]. left. split; first done. by exists n.
  Qed.

  Definition other_exact_at x w :=
    long_route x w = OtherInput ->
    forall y after, other x w (Returned y) after -> exact_result after y.

  Variable old : conversion_model W O E.

  Record projects_long x w : Prop := {
    same_route : conversion_path AsLong (feature old w x) = long_route x w;
    route_covers : long_route x w <> AlreadyExact ->
      forall out after, number_long x w out after ->
        convert old AsLong (long_route x w) x w out after;
    exact_visible : forall y after, number_long x w (Returned y) after ->
      exact_result after y -> feature old after y ExactInt = true;
    route_exact : other_exact_at x w
  }.

  Lemma project_long x w :
    exact_flags -> acquired_payload m -> preserves_copy m -> projects_long x w ->
    forall out after, number_long x w out after -> convert_call old AsLong x w out after.
  Proof.
    intros Hflag Ha Hcopy [Hroute Hcover Hvisible Hother] out after H.
    have Hexact : match out with Returned y => feature old after y ExactInt = true
      | Raised _ => True end.
    { destruct out as [y|e]; last done.
      apply Hvisible; first done.
      destruct (long_returned x w y after Hflag Ha Hcopy H) as [Hy|[Hr Hstep]]; first done.
      exact (Hother Hr _ _ Hstep). }
    rewrite /convert_call Hroute. destruct (long_route x w) eqn:Hr.
    { rewrite /long_route /= in Hr. rewrite /number_long in H.
      destruct (flags p w x ExactInt); first done.
      destruct (flags p w x HasInt), (flags p w x HasIndex); discriminate. }
    all: split; [by apply Hcover|destruct out; done].
  Qed.

  Lemma inexact_not_projected x w y after :
    conversion_path AsLong (feature old w x) = OtherInput ->
    feature old after y ExactInt = false ->
    ~convert_call old AsLong x w (Returned y) after.
  Proof.
    intros Hpath Hinexact. rewrite /convert_call Hpath /exact_feature Hinexact.
    by intros [_ Hbad].
  Qed.
End Dispatch.

Section Fallback.
  Context {W Slot E : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable p : integral_methods W Id E.
  Variable warning : method_target Id -> effect W unit E.
  Variable input : Id -> effect W Id E.
  Local Notation m := (indices p).
  Local Notation lookup := (find_special (method_attrs methods) trunc_name).
  Local Notation other := (other_input methods p warning input).

  Theorem exact_or_parsed x w y after :
    exact_flags p -> acquired_payload m -> preserves_copy m -> preserves_recovered p ->
    number_long p other x w (Returned y) after ->
    exact_result p after y \/
      (long_route p x w = OtherInput /\ lookup w x = None /\ input x w (Returned y) after).
  Proof.
    intros Hflag Ha Hcopy Hstable Hstep.
    destruct (long_returned p other x w y after Hflag Ha Hcopy Hstep) as [He|[Hr Hother]];
      first by left.
    destruct (other_returned methods p warning input x w y after Hother)
      as [Hinput|(_ & _ & tmp & _ & _ & _ & next & _ & _ & _ & _ & _ & Htrunc)];
      first by right.
    left. exact (truncated_result p tmp next y after Ha Hcopy Hstable Htrunc).
  Qed.

  Lemma exact_when_parsed x w :
    acquired_payload m -> preserves_copy m -> preserves_recovered p ->
    (long_route p x w = OtherInput -> lookup w x = None ->
      forall y after, input x w (Returned y) after -> exact_result p after y) ->
    other_exact_at p other x w.
  Proof.
    intros Ha Hcopy Hstable Hinput Hr y after Hother.
    destruct (other_returned methods p warning input x w y after Hother)
      as [[Hnone Hparse]|(_ & _ & tmp & _ & _ & _ & next & _ & _ & _ & _ & _ & Htrunc)].
    - exact (Hinput Hr Hnone _ _ Hparse).
    - exact (truncated_result p tmp next y after Ha Hcopy Hstable Htrunc).
  Qed.
End Fallback.
