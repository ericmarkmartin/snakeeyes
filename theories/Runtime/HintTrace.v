From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import base decidable numbers.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length LengthConversion
  ExceptionFilter LengthHint.
Local Open Scope Z_scope.

(* A local calculation can stop at any reentry boundary. No premises
   about an unselected fallback or about unvisited worlds are needed. *)
Section Traces.
  Context {W O E : Type} {maximum : Z}.
  Variable m : hint_protocol W O E maximum.
  Variable default : length_value maximum.
  Local Notation drop := (release_hint m).
  Local Notation test := (type_error m).
  Local Notation clear := (dismiss m).

  Lemma primary_at x w raw mid out after :
    effect_at (try_length m x) w raw mid ->
    primary m x w out after <-> filter_result test clear raw mid out after.
  Proof. apply filter_at. Qed.

  Lemma length_at x w n mid :
    effect_at (try_length m x) w (Returned (Some n)) mid ->
    effect_at (estimate m default x) w (Returned n) mid.
  Proof.
    intros Hlen. apply (chain_success_at _ _ (Some n) w mid).
    - intros out after. by rewrite (primary_at _ _ _ _ _ _ Hlen).
    - by intros.
  Qed.

  Lemma length_absent x w mid :
    effect_at (try_length m x) w (Returned None) mid ->
    forall out after, estimate m default x w out after <-> search m default x mid out after.
  Proof.
    intros Hlen. apply (chain_at (primary m x) (secondary m default x) None w mid).
    intros out after. by rewrite (primary_at _ _ _ _ _ _ Hlen).
  Qed.

  Lemma length_caught x w e mid ready :
    effect_at (try_length m x) w (Raised e) mid -> test e = true ->
    (forall final, clear e mid final <-> final = ready) ->
    forall out after, estimate m default x w out after <-> search m default x ready out after.
  Proof.
    intros Hlen He Hclear. apply (chain_at (primary m x) (secondary m default x) None w ready).
    intros out after. by rewrite (primary_at _ _ _ _ _ _ Hlen) /filter_result He Hclear.
  Qed.

  Lemma length_raised x w e mid :
    effect_at (try_length m x) w (Raised e) mid -> test e = false ->
    effect_at (estimate m default x) w (Raised e) mid.
  Proof.
    intros Hlen He. apply chain_error_at.
    intros out after. by rewrite (primary_at _ _ _ _ _ _ Hlen) /filter_result He.
  Qed.

  Lemma lookup_raised x w e mid :
    effect_at (lookup_hint m x) w (Raised e) mid ->
    effect_at (search m default x) w (Raised e) mid.
  Proof. apply chain_error_at. Qed.

  Lemma lookup_absent x w mid :
    effect_at (lookup_hint m x) w (Returned None) mid ->
    effect_at (search m default x) w (Returned default) mid.
  Proof. intros Hget. apply (chain_success_at _ _ None w mid); [done|by intros]. Qed.

  Lemma lookup_bound x f w mid :
    effect_at (lookup_hint m x) w (Returned (Some f)) mid ->
    forall out after, search m default x w out after <-> invoke m default f mid out after.
  Proof. apply (chain_at (lookup_hint m x) (invoke_optional m default) (Some f) w mid). Qed.

  Lemma call_caught f w e mid ready last :
    effect_at (call_hint m f) w (Raised e) mid -> test e = true ->
    (forall final, drop f (Some e) mid final <-> final = ready) ->
    (forall final, clear e ready final <-> final = last) ->
    effect_at (invoke m default f) w (Returned default) last.
  Proof.
    intros Hcall He Hdrop Hclear. apply (chain_success_at _ _ None w last); last by intros.
    have Hrelease := cleanup_at _ drop f _ _ _ ready Hcall Hdrop.
    have Hraw := chain_error_at _ (fun v => @succeed W _ E (Some v)) _ _ _ Hrelease.
    intros out after. by rewrite /call /catch_missing (filter_at _ _ _ _ _ _ _ _ Hraw)
      /filter_result He Hclear.
  Qed.

  Lemma call_value f w x mid ready :
    effect_at (call_hint m f) w (Returned x) mid ->
    (forall final, drop f None mid final <-> final = ready) ->
    forall out after, invoke m default f w out after <-> convert m default x ready out after.
  Proof.
    intros Hcall Hdrop. apply (chain_at (call m f) (convert_optional m default) (Some x) w ready).
    have Hrelease := cleanup_at _ drop f _ _ _ ready Hcall Hdrop.
    have Hraw := chain_success_at _ (fun v => @succeed W _ E (Some v))
      _ _ _ (Returned (Some x)) ready Hrelease ltac:(by intros).
    intros out after. by rewrite /call /catch_missing (filter_at _ _ _ _ _ _ _ _ Hraw).
  Qed.

  Lemma integer_raised x n w e after :
    classify_hint m w x = Integer n ->
    convert m default x w (Raised e) after <->
      (-(maximum+1) <= n < 0 /\ exists ready,
        drop x None w ready /\ invalid_length m NegativeLength ready e after) \/
      ((n < -(maximum+1) \/ maximum < n) /\ exists ready,
        invalid_length m LengthOverflow w e ready /\ drop x (Some e) ready after).
  Proof.
    intros Hn. have Hmax : 0 <= maximum.
    { have H1 := length_nonnegative maximum default.
      have H2 := Ssize.ssize_range (length_ssize default). lia. }
    rewrite /convert Hn /inspect.
    destruct (n <? -(maximum+1)) eqn:Hmin.
    - apply Z.ltb_lt in Hmin. split.
      + intros (mid & (err & He & Hraise) & Hdrop). injection He as ->.
        right. split; first lia. by exists mid.
      + intros [[Hbad _]|[_ (mid & Hraise & Hdrop)]]; first lia.
        exists mid. split; last done. by exists e.
    - apply Z.ltb_ge in Hmin. rewrite finish_length_raised. split.
      + intros [[Hbad Hstep]|[Hsign [Hbad Hstep]]].
        * left. split; [lia|done].
        * right. split; [lia|done].
      + intros [[Hbad Hstep]|[Hbad Hstep]].
        * left. split; [lia|done].
        * right. split; first lia. split; [lia|done].
  Qed.
End Traces.
