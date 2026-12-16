From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Truth Indexed
  SequenceStorage GraphCollection GraphSigned GraphSize GraphTruth ResolvedTruth.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Truth.

Section Handlers.
  Context `{Countable Id} {Σ : gFunctors} {Handle : Type}.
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

  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Local Notation offer :=
    (ResolvedTruth.slots cfg m sq has_mapping singleton has_bool).
  Local Notation requested := (truth_choice offer).
  Local Notation test := (ResolvedTruth.predicate invoke_bool).
  Local Notation count := (ResolvedTruth.count cfg m sq mapping_count).
  Local Notation semantic := (GraphTruth.slots cfg m sq has_mapping singleton has_bool).
  Local Notation predicate := (GraphTruth.predicate invoke_bool).
  Local Notation measure := (GraphTruth.measure cfg m sq has_mapping mapping_count).
  Local Notation query := (binding Σ Handle (api_result bool Id)).
  Local Notation size := (binding Σ Handle (api_result (length_value m) Id)).

  (* The receiver and the runtime return in exactly the same world
     on both sides, even for an exception raised after a mutation. *)
  Lemma equivalent (entry : query) :
    generic_truth_spec offer test count runtime receiver entry ⊣⊢
    generic_truth_spec semantic predicate measure runtime receiver entry.
  Proof.
    iSplit; iIntros "#H !>" (p x w) "Hp Hw";
      iApply (run_wand entry with "(H Hp Hw)"); iIntros (out) "Hpost";
      iDestruct "Hpost" as (after Hout) "[Hp Hw]"; iExists after; iFrame;
      iPureIntro; by apply ResolvedTruth.exact.
  Qed.

  Variable bool_handler : target -> query.
  Variable len_handler : target -> size.

  Definition predicate_call :=
    selected_spec runtime receiver requested (Some (BoolSlot (inl Predicate)))
      invoke_bool (bool_handler (inl Predicate)).

  (* Only the two individual suites can appear as truth methods.
     Object size itself could give a different answer. *)
  Definition size_slots : iProp Σ :=
    (□ ∀ protocol s, ⌜protocol <> ObjectSize⌝ -∗
      selected_spec runtime receiver (lookup protocol) (Some s)
        (invoke s) (len_handler (inr s)))%I.

  Definition bool_slots : iProp Σ :=
    (□ ∀ t, selected_spec runtime receiver requested (Some (BoolSlot t))
      (test t) (bool_handler t))%I.

  Definition length_slots : iProp Σ :=
    (□ ∀ t, selected_spec runtime receiver requested (Some (LengthSlot t))
      (count t) (len_handler t))%I.

  Hypothesis immediate : forall b p Φ,
    Φ (Returned b) ⊢ run (bool_handler (inl (Immediate b))) p Φ.

  Lemma boolean_handlers : predicate_call -∗ bool_slots.
  Proof.
    iIntros "#Htest !>" (t). iIntros "!>" (p x w [= Hchoice]) "Hp Hw".
    destruct (selected_form cfg m sq has_mapping singleton has_bool w x t Hchoice)
      as [->|[b ->]].
    - iApply ("Htest" with "[] Hp Hw"). iPureIntro. exact (f_equal Some Hchoice).
    - iApply immediate. iExists w. by iFrame.
  Qed.

  Lemma length_handlers : size_slots -∗ length_slots.
  Proof.
    iIntros "#Hsize !>" (t). iIntros "!>" (p x w [= Hchoice]) "Hp Hw".
    destruct (selected_size cfg m sq has_mapping singleton has_bool w x t Hchoice)
      as (protocol & s & -> & Hvia & Hslot).
    have Hsuite := reached_suite cfg m sq has_mapping singleton has_bool w x protocol Hvia.
    by iApply ("Hsize" $! protocol s with "[//] [//] Hp Hw").
  Qed.

  Lemma implement entry :
    forwards_truth offer runtime receiver bool_handler len_handler entry -∗
    predicate_call -∗ size_slots -∗
    generic_truth_spec semantic predicate measure runtime receiver entry.
  Proof.
    iIntros "Hforward Htest Hsize". rewrite -equivalent.
    iApply (implement_truth with "Hforward [Htest] [Hsize]").
    - by iApply boolean_handlers.
    - by iApply length_handlers.
  Qed.
End Handlers.
