From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Operators OperatorPhase Calls Comparison.

Section Trace.
  Context {W O E : Type}.
  Variable m : comparison_model W O E.
  Variable op : comparison.
  Variable x y : O.
  Local Notation first w := (prefer_reverse m w x y).

  (* A successful or failing first method has no reflected retry. Its
     effects still precede conversion and release of a returned value. *)
  Definition settled (out : api_result O E) :=
    match out with Returned v => Returned (Some v) | Raised e => Raised e end.

  Lemma comparison_at w mid result after :
    effect_at (enter_comparison m) w (Returned tt) mid ->
    effect_at (attempt m op x y (first mid)) mid (settled result) after ->
    effect_at (compare_call m op x y) w result after.
  Proof.
    intros Henter Hfirst out final.
    rewrite compare_call_effect (chain_at _ _ _ _ _ Henter) /comparison_body.
    split.
    - have Hnever : forall next, ~ attempt m op x y (first mid) mid (Returned None) next.
      { intros next Hbad. apply Hfirst in Hbad as [He _]. destruct result; discriminate. }
      intros Hrun. apply (ordered_first _ _ _ _ _ _ _ _ Hnever) in Hrun.
      destruct out, result; apply Hfirst in Hrun as [He Hfinal];
        simpl in He; try discriminate; injection He as ->; done.
    - intros [-> ->]. destruct result as [v|e].
      + apply PhaseValue. destruct (first mid) eqn:Hreverse;
          apply Accepted; by apply Hfirst.
      + apply PhaseError. destruct (first mid) eqn:Hreverse;
          apply Failed; by apply Hfirst.
  Qed.

  Lemma interpreted_at w mid value ready result after :
    identity_shortcut m op x y = None ->
    effect_at (enter_comparison m) w (Returned tt) mid ->
    effect_at (attempt m op x y (first mid)) mid (Returned (Some value)) ready ->
    effect_at (truth_and_release m value) ready result after ->
    effect_at (compare_bool m op x y) w result after.
  Proof.
    intros Hshortcut Henter Hfirst Htruth out final.
    rewrite compare_bool_effect Hshortcut.
    apply (chain_success_at _ _ value w ready); last done.
    by apply (comparison_at w mid).
  Qed.

  Lemma interpreted_failure w mid e after :
    identity_shortcut m op x y = None ->
    effect_at (enter_comparison m) w (Returned tt) mid ->
    effect_at (attempt m op x y (first mid)) mid (Raised e) after ->
    effect_at (compare_bool m op x y) w (Raised e) after.
  Proof.
    intros Hshortcut Henter Hfirst out final. rewrite compare_bool_effect Hshortcut.
    apply (chain_error_at _ _ e w after). by apply (comparison_at w mid).
  Qed.
End Trace.
