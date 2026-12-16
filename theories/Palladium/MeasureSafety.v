From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Tracing.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Length Analysis Decision DecisionObject
  ReturnObject ReturnSafety FrameLink FixedFrame ProjectionRoots ProjectionSweep ProjectionCaller
  TruthSequence TruthPredict Select SelectReport SelectChecks SelectSafety SelectUpdate SelectCollect
  MeasureCaller MeasureSweep MeasureReport MeasureTransfer.

Section Safety.
  Context `{Countable Id}.
  Variable outside : gmultiset Id.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault x y : Id.
  Variable w : sequence_state Id.
  Variable tests : gmap Id boolean_method.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable other : neighbor.
  Variable how : connect.
  Local Notation model := (sequence_model limit fault).
  Local Notation ask := (question limit fault tests).
  Local Notation method := (tests !! sequence_class hd).
  Local Notation measure := (measured_output limit fault).
  Local Notation answer := (operand_result how x y).
  Local Notation lang := (decision_machine (return_model model) (result_query ask)).
  Local Notation start := (enter [y;x] [] (short_circuit how tt)).
  Local Definition resources : gFunctors :=
    #[projectionΣ (Id := Id); ghost_varΣ (machine_state (sequence_state Id) Id)].

  Definition measured_exit (summary : report) (status : outcome Id)
      (σ : machine_state (result_world (sequence_state Id) Id) Id) :=
    ∃ r after, let out := answer r in let swept := projection_boundary outside fault after out in
      ask tt x w r after ∧ status = result_status out ∧
      σ = ((after,result_channel out),pending_error out) ∧
      heap_closed (objects swept) ∧ consistent (storage swept) ∧
      live (objects swept) (output_identity out) ∧ live (objects swept) fault ∧
      fixed_frame model (start_caller out measure_output) (swept,pending_error out)
        (measure_cost out) (measure after out) (swept,pending_error (measure after out)) ∧
      admits fault summary (measure after out).

  (* Apply both adequacy theorems to the very same erased execution.
     Object decoding identifies the exit used by the checker with
     the one delivered to the collector, even for nondeterministic
     callbacks. No second execution of the truth method is assumed. *)
  Theorem infer_measure_safe info summary :
    heap_closed (objects w) -> consistent (storage w) -> rooted (objects w) outside ->
    live (objects w) fault -> live (objects w) y ->
    payloads (storage w) !! x = Some (hd,Published family items) ->
    slot_evidence w (sequence_class hd) (known_slot info) ->
    predicts_count items (stored_count info) -> neighbor_evidence w x y hd other ->
    infer_measured_selection mode limit method x other family how y info = Some summary ->
    adequate (Λ := lang) NotStuck start ((w,None),None) (measured_exit summary).
  Proof.
    intros Hheap Hvalid Houtside Hfault Hy Hrow Hslot Hcount Hother.
    rewrite /infer_measured_selection.
    destruct (infer_selection mode limit family method how x y info) as [s|] eqn:Hinfer;
      last discriminate. intros [= <-].
    pose proof (selection_from_world fault w x y hd family items resources mode limit
      tests how info s Hheap Hvalid Hrow Hfault Hy Hslot Hcount Hinfer) as Htyped.
    have Hen : test_enabled tests w x family.
    { intros m Hmethod.
      rewrite (proj1 (sequence_route tests w x hd family items Hvalid Hrow)) in Hmethod.
      rewrite /infer_selection Hmethod /predict_truth in Hinfer.
      by destruct (allowed family (behavior m)). }
    have Hsafe := selection_collection_safe outside limit fault x y tests w how hd family items
      Hheap Hvalid Houtside Hfault Hy Hrow Hen.
    constructor; last exact (adequate_not_stuck _ _ _ _ Hsafe).
    intros threads τ status steps.
    destruct (adequate_result _ _ _ _ Htyped threads τ status steps)
      as (out & Hdecode & _ & _ & _ & Hresult & _).
    destruct (adequate_result _ _ _ _ Hsafe threads τ status steps)
      as (r & after & Htest & -> & -> & Hclosed & Hconsistent & Hlive & He & _).
    have Hactual : decode_object (result_channel (answer r)) (result_status (answer r)) =
      Some (answer r) by apply decode_object_exact.
    change (decode_object (result_channel (answer r)) (result_status (answer r)) = Some out)
      in Hdecode.
    rewrite Hactual in Hdecode. injection Hdecode as <-.
    exists r, after. split; first done. split; first done. split; first done.
    split; first done. split; first done. split; first done. split; first done. split.
    - exact (swept_measure_trace _ _ _ _ _ Hlive).
    - exact (measured_selection mode limit fault x y w tests hd family items other Hvalid Hrow
        Hother (known_slot info) how s r after Hslot Htest Hresult).
  Qed.
End Safety.
