From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorPhase Calls.

Definition comparison_order (reverse : bool) := if reverse then [true; false] else [false; true].

Section Comparison.
  Context {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable op : comparison.
  Variable x y : O.

  Definition ordered_comparison (reverse : bool) : effect W O E :=
    λ w, phase (attempt model op x y) (comparison_order reverse) w (fallback model op x y).

  Definition comparison_body : effect W O E :=
    λ w, ordered_comparison (prefer_reverse model w x y) w.

  Lemma compare_call_effect w out after :
    compare_call model op x y w out after <->
    chain (enter_comparison model) (λ _, comparison_body) w out after.
  Proof.
    split.
    - intros Hrun. destruct Hrun as [e last Hfail|mid r last Henter Hstep].
      + exists (Raised e), last. done.
      + exists (Returned tt), mid. done.
    - intros ([[]|e] & mid & Henter & Hnext).
      + eapply CompareSlots; [exact Henter|exact Hnext].
      + destruct Hnext as [-> ->]. by apply RecursionError.
  Qed.

  (* The order is fixed on entry. The first handler can change the
     world, so the second handler must observe the post-decline state. *)
  Lemma ordered_first reverse w out after :
    (forall mid, ~attempt model op x y reverse w (Returned None) mid) ->
    ordered_comparison reverse w out after ->
    match out with
    | Returned v => attempt model op x y reverse w (Returned (Some v)) after
    | Raised e => attempt model op x y reverse w (Raised e) after
    end.
  Proof.
    intros Hfirst Hrun. destruct reverse; eapply selected_first; eassumption.
  Qed.

  Lemma ordered_decline reverse w out after :
    (forall r mid, attempt model op x y reverse w r mid -> r = Returned None) ->
    ordered_comparison reverse w out after <->
      exists mid, attempt model op x y reverse w (Returned None) mid /\
        phase (attempt model op x y) [negb reverse] mid (fallback model op x y) out after.
  Proof. destruct reverse; intros Hfirst; by apply selected_decline. Qed.

  Lemma fallback_after_both reverse w out after :
    (forall r mid, attempt model op x y reverse w r mid -> r = Returned None) ->
    (forall mid r next, attempt model op x y reverse w (Returned None) mid ->
      attempt model op x y (negb reverse) mid r next -> r = Returned None) ->
    ordered_comparison reverse w out after <->
      exists mid next, attempt model op x y reverse w (Returned None) mid /\
        attempt model op x y (negb reverse) mid (Returned None) next /\
        fallback model op x y next out after.
  Proof.
    intros Hfirst Hsecond. rewrite (ordered_decline _ _ _ _ Hfirst). split.
    - intros (mid & Hleft & Htail).
      apply (proj1 (selected_decline _ _ _ _ _ _ _ (λ r last, Hsecond mid r last Hleft))) in Htail
        as (next & Hright & Hfallback).
      apply phase_empty in Hfallback. by exists mid, next.
    - intros (mid & next & Hleft & Hright & Hfallback).
      exists mid. split; first done. apply (proj2 (selected_decline _ _ _ _ _ _ _
        (λ r last, Hsecond mid r last Hleft))).
      exists next. split; first done. by apply phase_empty.
  Qed.

  Lemma interpreted_effect w out after :
    interpreted model op x y w out after <->
    chain (compare_call model op x y) (truth_and_release model) w out after.
  Proof.
    split.
    - intros Hrun. destruct Hrun as [e last Hfail|obj mid r last Hcompare Htruth].
      + exists (Raised e), last. done.
      + exists (Returned obj), mid. done.
    - intros ([obj|e] & mid & Hcompare & Hnext).
      + eapply ComparisonTruth; eassumption.
      + destruct Hnext as [-> ->]. by apply ComparisonError.
  Qed.

  Definition identity_shortcut :=
    if identical model x y then identity_result model op x y else None.

  Lemma compare_bool_effect w out after :
    compare_bool model op x y w out after <->
    match identity_shortcut with
    | Some b => succeed b w out after
    | None => chain (compare_call model op x y) (truth_and_release model) w out after
    end.
  Proof.
    rewrite /compare_bool /identity_shortcut.
    destruct (identical model x y), (identity_result model op x y); try done;
      apply interpreted_effect.
  Qed.
End Comparison.
