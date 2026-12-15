From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Analysis Infer InferAdequacy Initialization ReturnObject ReturnTyping ReturnSafety ReturnSequences
  FrameAnalysis FrameFacts Named Lowering Correspondence MethodEffect ObjectMethods.

Section Exit.
  Context `{Countable Id}.
  Variable fault x : Id.
  Implicit Types (w : sequence_state Id) (r : object_report) (out : api_result Id Id).

  Definition delivery_valid shape w (y : Id) :=
    match shape with
    | NeverReturns => False
    | LiveResult => True
    | SequenceResult kind info =>
        y = x ∧ ∃ header items,
          payloads (storage w) !! x = Some (header,Published kind items) ∧
          object_at (objects w) x (sequence_record header (Published kind items)) ∧
          predicts_count items (stored_count info) ∧ slot_evidence w (sequence_class header) (known_slot info)
    end.

  Definition object_report_valid r w out :=
    match out with
    | Returned y => delivery_valid (delivers_shape r) w y
    | Raised e => may_error r = true ∧ e = fault
    end.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.

  Lemma observe_delivery γ η r w out :
    graph_runtime objects γ id (sequence_extra fault γ η) w (pending_error out) -∗
    tracked_result fault x γ η r w out -∗ ⌜object_report_valid r w out⌝.
  Proof.
    iIntros "Hw Hresult". destruct out as [y|e]; last done.
    iDestruct "Hresult" as "[%Halias Hresult]".
    rewrite /object_report_valid /object_facts.
    destruct (delivers_shape r) as [| |kind info]; [by iDestruct "Hresult" as "[]"|done|].
    change (y = x) in Halias. subst y.
    iDestruct "Hresult" as (header items Hcount) "[Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hok Hrow].
    iPureIntro. split; first done. exists header, items.
    split; first done. split; [by apply Hok|done].
  Qed.
End Exit.

Section Adequacy.
  Context `{Countable Id, EqDecision Name}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable name : Name.
  Variable implementations : length_slot -> option (hook * Z).
  Local Notation active := (effectful_methods (sequence_model limit fault) fault implementations).
  Local Notation machine := (named_machine (Name := Name) (return_model active)).
  Local Notation start := (sequence_start h x header family items).
  Local Notation info := (starting_facts items).
  Local Definition resources : gFunctors :=
    #[invΣ; sequencesΣ Id; ghost_varΣ (machine_state (sequence_state Id) Id);
      ghost_varΣ (machine_state (result_world (sequence_state Id) Id) Id)].

  Hypothesis closed : heap_closed h.
  Hypothesis receiver : object_at h x (sequence_record header (Published family items)).
  Hypothesis reserved : live h fault.

  Theorem object_report_sound body rows r :
    item_marks x items rows ->
    inspect_object_methods mode limit family implementations name info rows body = Some r ->
    adequate (Λ := machine) NotStuck (NamedFrame [(name,x)] [] body) ((start,None),None)
      (object_exit objects (object_report_valid fault x r)).
  Proof.
    intros Hmarks. unfold inspect_object_methods.
    destruct (lower [name] [] body) as [c|] eqn:Hlower; last discriminate.
    intros Hinfer. eapply lift_lowered; first exact Hlower.
    eapply (sequence_returns fault h x header family items resources active c)
      with (Q := λ γ η, tracked_result fault x γ η r);
      [exact closed|exact receiver|exact reserved| |].
    - intros γ η δ. exact (object_methods_typed mode limit fault γ η δ x header family
        implementations items info rows c r Hmarks eq_refl Hinfer).
    - iIntros (γ η w out) "Hw _ Hresult". by iApply (observe_delivery with "Hw Hresult").
  Qed.

  Corollary inspect_object_methods_sound body r :
    inspect_object_methods mode limit family implementations name info
      (Some (alias_bits x items)) body = Some r ->
    adequate (Λ := machine) NotStuck (NamedFrame [(name,x)] [] body) ((start,None),None)
      (object_exit objects (object_report_valid fault x r)).
  Proof. by apply object_report_sound, exact_marks. Qed.
End Adequacy.
