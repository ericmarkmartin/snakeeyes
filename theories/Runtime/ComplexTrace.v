From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult
  Methods CheckedMethod Floating ResultCheck ComplexMethods.

Section Traces.
  Context `{Countable Id} {W Slot E D : Type}.
  Variable p : complex_methods W Id Slot E D.
  Local Notation fp := (numbers p).
  Local Notation m := (methods p).
  Local Notation payload := (complex_payload fp).
  Local Notation get := (descriptor_value (method_attrs m)).
  Local Notation release := (release_complex p).
  Local Notation check := (checks p).

  Variable x : Id.
  Variable w : W.
  Variable d : Id.
  Hypothesis Hnone : payload w x = None.
  Hypothesis Hmethod : lookup p w x = Some d.

  Lemma getter_error e last :
    effect_at (get d x) w (Raised e) last -> effect_at (parts p x) w (Raised e) last.
  Proof.
    intros Hg. unfold effect_at. rewrite (no_payload p x w Hnone).
    exact (failed_getter m complex_name _ _ x w d e last Hmethod Hg).
  Qed.

  Variable f : Id.
  Variable mid : W.
  Hypothesis Hget : effect_at (get d x) w (Returned f) mid.

  Lemma call_error e ready last :
    effect_at (call_function m f []) mid (Raised e) ready ->
    (forall after, unbind m f (Some e) ready after <-> after = last) ->
    effect_at (parts p x) w (Raised e) last.
  Proof.
    intros Hbody Hdrop. unfold effect_at. rewrite (no_payload p x w Hnone).
    exact (failed_body m complex_name _ _ x w d f mid e ready last Hmethod Hget Hbody Hdrop).
  Qed.

  Variable tmp : Id.
  Variables ready next : W.
  Hypothesis Hbody : effect_at (call_function m f []) mid (Returned tmp) ready.
  Hypothesis Hdrop : forall after, unbind m f None ready after <-> after = next.

  (* Both type inspection and the optional warning run in [next],
     after the last effect of dropping the captured callable. *)
  Lemma returned out after :
    effect_at (validate p x tmp) next out after ->
    effect_at (parts p x) w out after.
  Proof.
    intros Hresult. unfold effect_at. rewrite (no_payload p x w Hnone).
    exact (validate_at m complex_name _ _ x w d f mid tmp ready next out after
      Hmethod Hget Hbody Hdrop Hresult).
  Qed.

  Lemma exact_return z after :
    exact_complex p next tmp = true -> payload next tmp = Some z ->
    (forall last, release tmp None next last <-> last = after) ->
    effect_at (parts p x) w (Returned z) after.
  Proof.
    intros He Hp Hr. apply returned.
    exact (exact_at check release x tmp next z after He Hp Hr).
  Qed.
  Lemma invalid_return e staged after :
    exact_complex p next tmp = false -> payload next tmp = None ->
    effect_at (reject (A:=D * D) (invalid_complex p x tmp)) next (Raised e) staged ->
    (forall last, release tmp (Some e) staged last <-> last = after) ->
    effect_at (parts p x) w (Raised e) after.
  Proof.
    intros He Hp Hi Hr. apply returned.
    exact (invalid_at check release x tmp next e staged after He Hp Hi Hr).
  Qed.
  Lemma failed_warning e staged after :
    exact_complex p next tmp = false -> present check next tmp = true ->
    effect_at (warn_complex p x tmp) next (Raised e) staged ->
    (forall last, release tmp (Some e) staged last <-> last = after) ->
    effect_at (parts p x) w (Raised e) after.
  Proof.
    intros He Hp Hw Hr. apply returned.
    exact (warning_failed check release x tmp next e staged after He Hp Hw Hr).
  Qed.
  Lemma warned_return z staged after :
    exact_complex p next tmp = false -> present check next tmp = true ->
    effect_at (warn_complex p x tmp) next (Returned tt) staged -> payload staged tmp = Some z ->
    (forall last, release tmp None staged last <-> last = after) ->
    effect_at (parts p x) w (Returned z) after.
  Proof.
    intros He Hp Hw Hz Hr. apply returned.
    exact (warned_at check release x tmp next staged z after He Hp Hw Hz Hr).
  Qed.
End Traces.
