From Stdlib Require Import Bool ZArith Lia ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Length Truth.
From SnakeEyes.Palladium Require Import Language Sequences Length Analysis AbstractCalls
  PairFacts TruthSequence Select SelectReport SelectChecks SelectUpdate MeasureCaller MeasureReport.

Section Facts.
  Context `{Countable Id}.
  Variable w : sequence_state Id.
  Variable x y : Id.
  Variable hd : sequence_header Id.

  (* The summary never needs two descriptions of an aliased receiver.
     A known distinct operand has its own row and independent count,
     even when the two headers name the same class. *)
  Definition neighbor_evidence (other : neighbor) :=
    match other with
    | None => True
    | Some (shared,info) => y ≠ x -> ∃ header kind rows,
        payloads (storage w) !! y = Some (header,Published kind rows) ∧
        (shared = true <-> sequence_class hd = sequence_class header) ∧
        predicts_count rows (stored_count info) ∧
        slot_evidence w (sequence_class header) (known_slot info)
    end.

  Lemma change_preserves_other family items next store :
    consistent (storage w) ->
    payload_change x hd family items w next store ->
    consistent store ∧ (y ≠ x -> payloads store !! y = payloads (storage w) !! y).
  Proof.
    intros Hvalid Hchange. destruct Hchange; first done;
      split; try by apply put_consistent.
    all: intros Hne; by rewrite /put_payload /= lookup_insert_ne.
  Qed.
End Facts.

Section Transport.
  Context `{Countable Id}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault x y : Id.
  Variable w : sequence_state Id.
  Variable tests : gmap Id boolean_method.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable other : neighbor.
  Local Notation ask := (question limit fault tests tt).
  Local Notation method := (tests !! sequence_class hd).
  Local Notation read := (measure_choice mode limit method x other).

  Hypothesis Hvalid : consistent (storage w).
  Hypothesis Hrow : payloads (storage w) !! x = Some (hd,Published family items).
  Hypothesis Hother : neighbor_evidence w x y hd other.

  Lemma measured_neighbor b after :
    y ≠ x -> ask x w (Returned b) after ->
    admits fault (measure limit (neighbor_after mode method other))
      (length_result (inspect_length limit fault after y)).
  Proof.
    intros Hne Htest. destruct other as [[shared info]|]; last apply unknown_sound.
    destruct (Hother Hne) as (h & kind & rows & Hrows & Hclasses & Hcount & Hslot).
    destruct (question_change limit fault tests w x hd family items Hvalid Hrow _ _ Htest)
      as [_ (ys & Hchange)].
    destruct (change_preserves_other w x y hd family items ys _ Hvalid Hchange)
      as [Hstore Hy].
    eapply measurement_sound; [exact Hstore|rewrite (Hy Hne); exact Hrows| |].
    - by destruct method.
    - have Hroute := proj1 (sequence_route tests w x hd family items Hvalid Hrow).
      destruct method as [m|] eqn:Hmethod.
      + apply (boolean_selected _ _ _ _ _ _ _ _ Hroute) in Htest as (r & Hstep & Hout).
        destruct r as [[]|e]; last discriminate.
        exact (neighboring_slot fault x w after hd family items (sequence_class h)
          mode (behavior m) shared info Hvalid Hrow Hclasses Hslot Hstep).
      + apply (fallback_selected _ _ _ _ _ _ _ Hroute) in Htest as [_ ->]. exact Hslot.
  Qed.

  (* Both queries below use the same stored count and the first
     leaves the world unchanged. Separate truth slots and effectful
     length methods have no such rule. *)
  Lemma measured_receiver known how b after ordinary :
    slot_evidence w (sequence_class hd) known ->
    selected_identity how x y b = x ->
    ask x w (Returned b) after ->
    admits fault ordinary (length_result (inspect_length limit fault after x)) ->
    admits fault (own_measure method known how (bool_decide (y = x)) ordinary)
      (length_result (inspect_length limit fault after x)).
  Proof.
    intros Hknown Hchoice Htest Hmeasure.
    destruct method as [m|] eqn:Hmethod; first done.
    destruct known as [[|n|]|]; try done.
    destruct (decide (y = x)) as [Heq|Hne]; first by rewrite bool_decide_true.
    rewrite bool_decide_false //.
    destruct (sequence_route tests w x hd family items Hvalid Hrow) as [Hb Hslot].
    rewrite Hmethod in Hb. apply (fallback_selected _ _ _ _ _ _ _ Hb) in Htest as [Ha ->].
    change (slots w !! sequence_class hd = Some StoredLength) in Hknown.
    rewrite Hknown in Hslot. rewrite /fallback Hslot in Ha.
    rewrite /inspect_length Hslot in Hmeasure |- *.
    destruct (slot_result limit fault StoredLength x w) as [n|e]; last discriminate.
    change (Returned b = (Returned (negb (Z.eqb (length_Z n) 0)) : api_result bool Id)) in Ha.
    injection Ha as Ha.
    destruct how, b; try by exfalso; apply Hne.
    - symmetry in Ha. apply negb_false_iff in Ha. apply Z.eqb_eq in Ha.
      change (0 <= length_Z n <= 0)%Z. lia.
    - symmetry in Ha. apply negb_true_iff in Ha. apply Z.eqb_neq in Ha.
      apply positive_values_sound; last done.
      have Hnonneg : (0 <= length_Z n)%Z by apply length_nonnegative. lia.
  Qed.

  (* Apply the summary of the selected path only after the test.
     Exceptional test outcomes bypass the second frame. *)
  Theorem measured_selection known how s r after :
    slot_evidence w (sequence_class hd) known ->
    ask x w r after ->
    selection_result fault x hd family s after (operand_result how x y r) ->
    admits fault (fold_selection (read known how y) s)
      (measured_output limit fault after (operand_result how x y r)).
  Proof.
    intros Hknown Htest. destruct r as [b|e].
    - change (operand_result how x y (Returned b))
        with (Returned (selected_identity how x y b) : api_result Id Id).
      intros (info & rows & Hpath & Hcount & Hrows & Hslot).
      eapply selected_report; first exact Hpath.
      change (admits fault (read known how y (selected_identity how x y b) info)
        (length_result (inspect_length limit fault after (selected_identity how x y b)))).
      rewrite /measure_choice.
      destruct (decide (selected_identity how x y b = x)) as [Heq|Hne].
      + rewrite bool_decide_true // Heq.
        apply (measured_receiver known how b after _ Hknown Heq Htest).
        destruct (question_change limit fault tests w x hd family items Hvalid Hrow _ _ Htest)
          as [_ (ys & Hchange)].
        have Hstore := proj1 (change_preserves_other w x y hd family items ys _ Hvalid Hchange).
        exact (measurement_sound limit fault after x hd family rows info Hstore Hrows Hcount Hslot).
      + rewrite bool_decide_false //.
        have Heq : selected_identity how x y b = y by destruct how, b; done.
        rewrite Heq in Hne |- *. by apply (measured_neighbor b).
    - intros [Hfailure ->]. by apply selection_failure.
  Qed.
End Transport.
