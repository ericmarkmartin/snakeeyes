From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods BindTarget.

Section Check.
  Context `{Countable Id} {W Slot E R : Type}.
  Variable m : method_model W Id Slot E.
  Variable key : list Z.
  Local Notation bound := (bind_descriptors m).
  Local Notation lookup := (find_special (method_attrs m) key).
  Variable validate : Id -> Id -> effect W R E.
  Variable fallback : Id -> effect W R E.

  (* LookupSpecial binds the descriptor. A missing method takes the
     fallback. A lookup or body exception propagates. The captured
     callable is released before a successful result is validated. *)
  Definition unbind f := drop_target m (Target f None).
  Definition invoke f := call_function m f [].
  Definition bound_invoke d x := chain (descriptor_value (method_attrs m) d x)
    (λ f, cleanup unbind f (invoke f)).

  Lemma selected_equiv d x w out after :
    selected_call bound [] d x w out after <-> bound_invoke d x w out after.
  Proof.
    unfold selected_call, prepare_target. cbn [direct_target bind_descriptors direct_plan].
    rewrite chain_assoc. split.
    - intros ([f|e] & mid & Hget & Hrest).
      + exists (Returned f),mid. split; first done.
        by destruct Hrest as (target & ready & [-> ->] & Hcall).
      + by exists (Raised e),mid.
    - intros ([f|e] & mid & Hget & Hrest).
      + exists (Returned f),mid. split; first done.
        by exists (Returned (Target f None)),mid.
      + by exists (Raised e),mid.
  Qed.

  Definition checked_call d x := chain (bound_invoke d x) (validate x).
  Definition method_or x : effect W R E := λ w,
    match lookup w x with
    | Some d => checked_call d x w
    | None => fallback x w
    end.

  Lemma absent x w : lookup w x = None -> method_or x w = fallback x w.
  Proof. intros Hnone. by rewrite /method_or Hnone. Qed.
  Lemma selected x w d : lookup w x = Some d -> method_or x w = checked_call d x w.
  Proof. intros Hfound. by rewrite /method_or Hfound. Qed.

  Lemma failed_getter x w d e after :
    lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs m) d x) w (Raised e) after ->
    effect_at (method_or x) w (Raised e) after.
  Proof.
    intros Hlookup Hget. unfold effect_at. rewrite (selected _ _ _ Hlookup).
    by apply chain_error_at, chain_error_at.
  Qed.

  Lemma bound_call d x f w mid answer ready after :
    effect_at (descriptor_value (method_attrs m) d x) w (Returned f) mid ->
    effect_at (call_function m f []) mid answer ready ->
    (forall last, drop_target m (Target f None) (pending answer) ready last <-> last = after) ->
    effect_at (bound_invoke d x) w answer after.
  Proof.
    intros Hget Hbody Hdrop. eapply chain_success_at; first exact Hget.
    eapply cleanup_at; [exact Hbody|exact Hdrop].
  Qed.

  Lemma failed_body x w d f mid e ready after :
    lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs m) d x) w (Returned f) mid ->
    effect_at (call_function m f []) mid (Raised e) ready ->
    (forall last, drop_target m (Target f None) (Some e) ready last <-> last = after) ->
    effect_at (method_or x) w (Raised e) after.
  Proof.
    intros Hlookup Hget Hbody Hdrop. unfold effect_at. rewrite (selected _ _ _ Hlookup).
    apply chain_error_at. exact (bound_call _ _ _ _ _ _ _ _ Hget Hbody Hdrop).
  Qed.

  Lemma validate_at x w d f mid tmp ready next answer after :
    lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs m) d x) w (Returned f) mid ->
    effect_at (call_function m f []) mid (Returned tmp) ready ->
    (forall last, drop_target m (Target f None) None ready last <-> last = next) ->
    effect_at (validate x tmp) next answer after ->
    effect_at (method_or x) w answer after.
  Proof.
    intros Hlookup Hget Hbody Hdrop Hv. unfold effect_at. rewrite (selected _ _ _ Hlookup).
    eapply chain_success_at; last exact Hv.
    exact (bound_call _ _ _ _ _ _ _ _ Hget Hbody Hdrop).
  Qed.
End Check.
