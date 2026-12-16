From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Boxing.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionLength ExpressionRebinding LengthSpecialize LengthSpecialCases FrameSteps.

(* A different runtime uses a mutable callable. At entry it behaves
   exactly like builtin len. The argument replaces the global and also
   changes what invoking the old, already captured identity does. *)
Definition mutable_invoke f xs : effect environment identity identity :=
  λ w, match f, xs, global_len w with
    | Original, [x], Some Replacement => succeed x w
    | _, _, _ => invoke f xs w
    end.
Definition mutable_api := replace_calls api mutable_invoke.

Local Notation before := (initial Normal).
Local Notation after := (changed before).

Lemma looks_like_length x out final :
  call_object mutable_api Original [x] before out final <->
  boxed_size integers (raw_length mutable_api) x before out final.
Proof. done. Qed.

Lemma invalid_after_switch : ¬ builtin_length mutable_api integers Original.
Proof.
  intros Hbuiltin.
  have Hbad : call_object mutable_api Original [Receiver] after (Returned Receiver) after by done.
  apply Hbuiltin in Hbad.
  have Hactual := boxed_at after (ltac:(done)).
  by apply Hactual in Hbad as [Hbad _].
Qed.

Example untrusted_snapshot :
  ¬ length_evidence mutable_api integers (inspect_length before) before.
Proof.
  intros H. apply invalid_after_switch. by apply (H LenName Original eq_refl eq_refl).
Qed.

Definition cautious := LengthSnapshot (observed_binding (inspect_length before)) (λ _, false).
Example preserve_mutable_call :
  length_evidence mutable_api integers cautious before ∧
  specialize_length table cautious program = program.
Proof. split; last done. by intros name f Hget Hbad. Qed.

(* In this model an eager rewrite would change a visible identity.
   The counterexample uses the same receiver, spelling, initial lookup
   and initial callable behavior as the successful specialization. *)
Theorem mutable_result how post :
  evaluate_return mutable_api table locals how program before post <->
  post (Returned (ObjectValue Receiver)) after.
Proof.
  cbn [program argument global_unary evaluate_return evaluate evaluate_all followed].
  rewrite /followed /= !observe_success.
  rewrite (observe_lift ObjectValue (resolve_len LenName))
    (observe_at _ _ _ _ _ _ _ (lookup_initial Normal)) /= !observe_success.
  have Hswitch : effect_at (mutable_invoke Switch []) before (Returned Receiver) after by intros.
  rewrite observe_lift (observe_at _ _ _ _ _ _ _ Hswitch) /=.
  have Hcall : effect_at (mutable_invoke Original [Receiver]) after (Returned Receiver) after
    by intros.
  by rewrite observe_lift (observe_at _ _ _ _ _ _ _ Hcall).
Qed.

Lemma eager_result how post :
  evaluate_return mutable_api table locals how (explicit_length argument) before post <->
  post (Returned (ObjectValue Seven)) after.
Proof.
  cbn [explicit_length argument evaluate_return evaluate evaluate_all followed].
  rewrite /followed /= !observe_success observe_lift.
  have Hswitch : effect_at (mutable_invoke Switch []) before (Returned Receiver) after by intros.
  rewrite (observe_at _ _ _ _ _ _ _ Hswitch) /= observe_lift.
  have Hsize : effect_at (measure Receiver) after (Returned small) after by intros.
  rewrite (observe_at _ _ _ _ _ _ _ Hsize) /= observe_lift.
  have Hbox : effect_at (box_length integers small) after (Returned Seven) after.
  { intros out final. split; first by intros [Hrun _]. intros [-> ->]. done. }
  by rewrite (observe_at _ _ _ _ _ _ _ Hbox).
Qed.

Example early_evidence_insufficient :
  let asks_for_receiver := λ (r : expression_result identity) (_ : environment), r = Returned (ObjectValue Receiver) in
  evaluate_return mutable_api table locals Possible program before asks_for_receiver ∧
  ¬ evaluate_return mutable_api table locals Possible (explicit_length argument) before
    asks_for_receiver.
Proof. intros post. by rewrite mutable_result eager_result. Qed.
