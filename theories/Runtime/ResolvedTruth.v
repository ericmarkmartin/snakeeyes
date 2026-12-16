From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Truth Indexed
  SequenceStorage GraphCollection GraphSigned GraphSize GraphTruth.

(* Resolving Via MappingSize or Via SequenceSize identifies a suite.
   An implementation also needs the actual method within that suite.
   Two classes with mapping length need not share a method body. *)
Definition target := (source + size_slot)%type.

Section Resolution.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable m : Z.
  Local Notation state := (queue_state Id).
  Variable sq : sequence_model state Id Id m.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state (length_value m) Id.
  Variable singleton : Id -> option bool.
  Variable has_bool : state -> Id -> bool.
  Variable invoke_bool : Id -> effect state bool Id.
  Local Notation sequence := (GraphSize.sequence cfg m sq).
  Local Notation mapping := (GraphSize.mapping cfg has_mapping).
  Local Notation lookup := (GraphSize.lookup cfg m sq has_mapping).
  Local Notation invoke := (GraphSize.invoke cfg m sq mapping_count).
  Local Notation direct := (GraphTruth.boolean cfg singleton has_bool).
  Local Notation choice := (GraphTruth.choice cfg m sq has_mapping singleton has_bool).
  Local Notation action :=
    (GraphTruth.truth cfg m sq has_mapping mapping_count singleton has_bool invoke_bool).

  Definition length_slot w x :=
    match mapping w x with
    | Some s => Some s
    | None => sequence w x
    end.

  Definition slots w x : option target * option target :=
    (inl <$> direct w x, inr <$> length_slot w x).

  Definition select w x := select_truth (slots w x).

  Definition predicate (t : target) x : effect state bool Id :=
    match t with
    | inl tag => GraphTruth.predicate invoke_bool tag x
    | inr _ => λ _ _ _, False
    end.

  Definition count (t : target) x : effect state (length_value m) Id :=
    match t with
    | inr s => invoke s x
    | inl _ => λ _ _ _, False
    end.

  Definition truth := truth_call slots predicate count.

  Lemma selected_bool w x tag :
    select w x = BoolSlot (inl tag) <-> choice w x = BoolSlot tag.
  Proof.
    rewrite /select /slots /GraphTruth.choice /GraphTruth.slots /select_truth.
    destruct (direct w x).
    - simpl. by split; intros [= ->].
    - destruct (length_slot w x), (length_route cfg m sq has_mapping w x);
        split; discriminate.
  Qed.

  Lemma selected_form w x t :
    select w x = BoolSlot t ->
    t = inl Predicate \/ exists b, t = inl (Immediate b).
  Proof.
    intros Hsel. destruct t as [tag|s].
    - apply selected_bool, chooses_bool in Hsel as [_ [[b [_ ->]]|[_ [_ ->]]]].
      + right. by exists b.
      + by left.
    - rewrite /select /slots /select_truth in Hsel.
      by destruct (direct w x), (length_slot w x).
  Qed.

  Lemma selected_default w x :
    select w x = DefaultTrue <-> choice w x = DefaultTrue.
  Proof.
    rewrite /select /slots /GraphTruth.choice /GraphTruth.slots /select_truth.
    destruct (direct w x); first by split; discriminate.
    rewrite /length_slot /length_route. by destruct (mapping w x), (sequence w x).
  Qed.

  Lemma selected_size w x t :
    select w x = LengthSlot t ->
    exists protocol s, t = inr s /\ choice w x = LengthSlot (Via protocol) /\
      lookup protocol w x = Some s.
  Proof.
    rewrite /select /slots /GraphTruth.choice /GraphTruth.slots /select_truth.
    destruct (direct w x); first by discriminate.
    rewrite /length_slot /length_route /GraphSize.lookup.
    destruct (mapping w x) as [s|].
    - intros [= <-]. by exists MappingSize,s.
    - destruct (sequence w x) as [s|]; last by discriminate.
      intros [= <-]. by exists SequenceSize,s.
  Qed.

  Lemma reached_suite w x protocol :
    choice w x = LengthSlot (Via protocol) -> protocol <> ObjectSize.
  Proof.
    intros Hchoice. apply chooses_length in Hchoice as [_ [[_ Hvia]|[_ [_ Hvia]]]]; congruence.
  Qed.

  Lemma via w x protocol :
    choice w x = LengthSlot (Via protocol) ->
    exists s, select w x = LengthSlot (inr s) /\ lookup protocol w x = Some s.
  Proof.
    rewrite /select /slots /GraphTruth.choice /GraphTruth.slots /select_truth.
    destruct (direct w x); first by discriminate.
    rewrite /length_slot /length_route /GraphSize.lookup.
    destruct (mapping w x) as [s|]; first by intros [= <-]; exists s.
    destruct (sequence w x) as [s|]; last by discriminate.
    by intros [= <-]; exists s.
  Qed.

  Lemma exact w x out after :
    truth x w out after <-> action x w out after.
  Proof.
    split; intros Hrun; destruct Hrun as [tag out last Hsel Hrun|tag n last Hsel Hrun|Hsel].
    - destruct tag as [tag|s]; last done.
      eapply TruthBool; [apply selected_bool|]; eassumption.
    - destruct (selected_size _ _ _ Hsel) as (protocol & s & -> & Hroute & Hslot).
      eapply TruthLength; first exact Hroute. eapply Dispatch; eassumption.
    - apply TruthDefault. by apply selected_default.
    - eapply TruthBool; [apply selected_bool|]; eassumption.
    - destruct tag as [b| |protocol]; try done.
      destruct (via _ _ _ Hsel) as (s & Hroute & Hslot).
      eapply TruthLength; first exact Hroute. exact (known_slot Hslot Hrun).
    - apply TruthDefault. by apply selected_default.
  Qed.

  Lemma exact_at w x out after :
    effect_at (truth x) w out after <-> effect_at (action x) w out after.
  Proof. unfold effect_at. by setoid_rewrite exact. Qed.
End Resolution.
