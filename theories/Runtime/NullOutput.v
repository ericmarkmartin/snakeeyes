From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult Objects ParseArgs
  GraphArguments ArgumentChoice RequiredObject FirstSlot.

(* The return from Py_XNewRef on a null fallback is a successful
   absence. The error indicator distinguishes it from rejection. *)
Definition nullable_selection {O E} (r : report O E) : api_result (option O) E :=
  match status r with
  | Raised e => Raised e
  | Returned _ =>
      match writes r with Some x :: _ => Returned (Some x) | _ => Returned None end
  end.

Definition select_or_null {W O E} (m : parser W O E) p t : effect W (option O) E :=
  λ w out after, ∃ r, parse m TupleInput p (Some t) w r after ∧ out = nullable_selection r.

Lemma nullable_first {O E} (r : report O E) out :
  gives_first r out -> nullable_selection r = map_result Some out.
Proof.
  destruct out as [x|e]; unfold nullable_selection.
  - intros [Hs [rest Hw]]. by rewrite Hs Hw.
  - intros [Hs _]. by rewrite Hs.
Qed.

Section Graph.
  Context `{Countable Id}.
  Variable system typ : Id.
  Local Notation model := (arguments system typ).
  Local Notation current := (receipt system typ).

  Definition null_result p h t := nullable_selection (current p h t).

  Lemma null_exact p h t :
    effect_at (select_or_null model p t) h (null_result p h t) h.
  Proof.
    intros out after. split.
    - intros (r & Hrun & ->). apply receipt_exact in Hrun as [-> ->]. done.
    - intros [-> ->]. exists (current p h t). split; last done. by apply receipt_exact.
  Qed.

  Lemma null_omitted p h t :
    omitted p h t -> null_result p h t = Returned None.
  Proof. intros Ho. by rewrite /null_result (proj1 (omission _ _ _ _ _) Ho). Qed.

  Lemma null_supplied p h t :
    ¬ omitted p h t ->
    null_result p h t = map_result Some (head_result system typ p h t).
  Proof.
    intros Hg. apply nullable_first. by apply (written_or_raised system typ p h t t).
  Qed.

  Theorem absent_iff p h t :
    null_result p h t = Returned None <-> omitted p h t.
  Proof.
    split; last by apply null_omitted.
    destruct (base.decide (omitted p h t)) as [Ho|Hg]; first done.
    rewrite (null_supplied _ _ _ Hg). by destruct (head_result system typ p h t).
  Qed.

  Theorem null_without_exception p h t :
    encode_result id None (null_result p h t) = (None,None) <-> omitted p h t.
  Proof.
    rewrite -absent_iff. by destruct (null_result p h t) as [[x|]|e].
  Qed.

  Lemma null_pending p h t :
    pending (null_result p h t) = pending (status (current p h t)).
  Proof.
    unfold null_result, nullable_selection.
    destruct (status (current p h t)); last done.
    by destruct (writes (current p h t)) as [|[x|] rest].
  Qed.
End Graph.
