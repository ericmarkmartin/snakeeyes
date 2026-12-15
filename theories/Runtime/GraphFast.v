From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Indexed
  Collections Sequence SequenceIterator ListConversion FastInput ConversionProgram ConversionDispatch
  SequenceStorage HintExample ArrayDrainExample GraphCollection GraphCollectionAPI GraphCopy GraphSplice GraphConvert ConvertIterator.

Section Fast.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable empty : option Id.
  Variable f : failure.
  Variable n : Length.length_value maximum.
  Variable refusal : Id -> obj.
  Variable matches : Id -> bool.
  Variable detail : list Z -> Id -> obj.
  Local Notation state := (queue_state Id).
  Local Notation src := (source_id cfg).
  Local Notation run_copy := (GraphCopy.perform cfg).
  Variable base : collection_model state Id Id.
  Variable ops : sequence_ops state Id Id.
  Local Notation listed := (compute cfg empty f n refusal base ListPayload).
  Implicit Types (w after : state) (x y : Id) (msg : list Z).

  (* The selected stream is its own iterator. An outside object
     reports its own acquisition error. The exact built-in path
     bypasses acquisition entirely. *)
  Definition opening x : copy_request Id :=
    if bool_decide (x = src) then RetainResult x else ReportError (report cfg (refusal x)).
  Definition first x : program state Id Id := λ w, run_copy w (opening x).
  Definition replacement msg e := report cfg (detail msg e).
  Definition report_message : fast_diagnostic state Id := λ msg e w, (replacement msg e,w).

  Definition protocol := ConversionProgram first matches listed (λ _ _ w, w).
  Definition observed : sequence_ops state Id Id := {|
    has_slot := has_slot ops; features := features ops; apply_sequence := apply_sequence ops;
    Sequence.exact := GraphCollectionAPI.exact cfg; acquire := acquire ops;
    type_error := type_error ops; replace_error := replace_error ops;
    to_list_and_release := to_list_and_release ops
  |}.

  Definition rules := ConversionDispatch.fast_base observed report_message.
  Definition model := ConversionDispatch.fast_model protocol observed report_message.
  Definition execute := ConversionDispatch.fast_run protocol observed report_message.

  Lemma valid_opening w x : safe cfg w -> valid w (opening x).
  Proof.
    intros Hsafe. rewrite /opening. destruct (bool_decide (x = src)) eqn:Hx.
    - apply bool_decide_eq_true in Hx. subst x. exact (source_live _ _ Hsafe).
    - exact (fault_live _ _ Hsafe (refusal x)).
  Qed.

  Lemma shaped_list : shaped protocol (Sequence.exact observed ListPayload).
  Proof. exact (list_shape cfg empty f n refusal base). Qed.

  Lemma computed x msg : implements (fast model x msg) (execute x msg).
  Proof. exact (fast_ok protocol observed report_message x msg shaped_list). Qed.

  Lemma direct x msg w :
    fast_input observed w x = true -> execute x msg w = (Returned x,w).
  Proof. intros Hfast. by rewrite /execute /fast_run Hfast. Qed.

  Lemma drained msg w :
    safe cfg w -> execute src msg w = GraphCollection.convert cfg f n ListPayload w.
  Proof.
    intros Hsafe. rewrite /execute /fast_run /fast_input.
    cbn [observed Sequence.exact]. rewrite !source_unknown //=.
    rewrite /ConversionProgram.run /transfer /checked /protocol /= /first /opening
      bool_decide_true //.
    change (((listed src w).1,(listed src w).2) = GraphCollection.convert cfg f n ListPayload w).
    rewrite -surjective_pairing.
    rewrite /compute /choose /sequence_op /select_route /shortcut /GraphSplice.exact_input.
    rewrite !source_unknown //=. rewrite /ConvertIterator.iterate /plan bool_decide_true //.
  Qed.

  Lemma rejected x msg w :
    fast_input observed w x = false -> x ≠ src ->
    let e := report cfg (refusal x) in
    execute x msg w = (Raised (if matches e then replacement msg e else e),w).
  Proof.
    intros Hother Hne. rewrite /execute /fast_run Hother.
    rewrite /ConversionProgram.run /transfer /checked /protocol /= /first /opening
      bool_decide_false //.
    rewrite /bind /=. by destruct (matches (report cfg (refusal x))).
  Qed.
End Fast.
