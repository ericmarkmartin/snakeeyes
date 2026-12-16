From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Resources Sequences Length Safety Analysis Infer
  AbstractCalls InferSound MethodEffect MethodInfer MethodSound Decision DecisionTyping
  DecisionAnalysis DecisionProof TruthType TruthSafety SeparateTruth SeparateTyping.

(* Let each decision leaf invoke ordinary length methods implemented
   by Palladium programs. The test itself can have different methods. *)
Definition check_method_tree {Label} mode limit family implementations
    (inspect : Label -> nat -> facts -> option (prediction facts)) d rs :=
  analyze_decision inspect
    (λ body info, infer_with mode family (method_read mode limit family implementations)
      info rs body) (S d) (length rs).

Section Checker.
  Context {Label : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable implementations : length_slot -> option (hook * Z).
  Variable ask : Label -> runtime_action (sequence_state Id) Id bool.
  Variable inspect : Label -> nat -> facts -> option (prediction facts).
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable d : nat.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation active := (effectful_methods (sequence_model limit fault) fault implementations).

  Theorem method_tree_typed items info rs zs tree r :
    inspectors_correct ask fault γ δ objects aux inspect (describes γ η x hd family d) (S d) ->
    predicts_count items (stored_count info) -> registers rs zs ->
    check_method_tree mode limit family implementations inspect d rs tree info = Some r ->
    decision_typed active ask γ δ objects aux
      (alias_context γ η x hd d family items info) zs tree (observed (admits fault r)).
  Proof.
    intros Htest Hcount Hregs Hinfer. eapply analyze_decision_sound;
      [exact Htest| |by exists items|exact Hinfer].
    intros body a result Γ Hscope (ys & Hys & ->) Hr.
    exact (infer_with_sound mode limit fault γ η δ x hd family _ _
      (method_read_correct mode limit fault γ η δ x hd family implementations)
      body d ys a rs zs result Hscope Hys Hregs Hr).
  Qed.
End Checker.

Section Split.
  Context `{Countable Id}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable implementations : length_slot -> option (hook * Z).
  Variable tests : gmap Id length_slot.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable methods : gmap Id length_slot.
  Variable d : nat.
  Local Notation active := (effectful_methods (sequence_model limit fault) fault implementations).
  Local Notation ask := (separate_question limit fault tests).
  Local Notation inspect := (separate_prediction limit (tests !! sequence_class hd)).
  Local Notation start := (alias_start h x hd family items methods).

  Theorem separate_method_safe info rs zs tree r (φ : outcome Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record hd (Published family items)) ->
    live h fault -> slot_evidence start (sequence_class hd) (known_slot info) ->
    predicts_count items (stored_count info) -> registers rs zs ->
    check_method_tree mode limit family implementations inspect d rs tree info = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := decision_machine active ask) NotStuck
      (enter (receiver_locals x d) zs tree) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Hclosed Hx Hreserved Hslot Hcount Hregs Hcheck Hpost.
    eapply alias_decision_safe; [done|exact Hx|done|exact Hslot| |exact Hpost].
    intros γ η δ. eapply method_tree_typed; [apply separate_inspector|done|exact Hregs|exact Hcheck].
  Qed.
End Split.
