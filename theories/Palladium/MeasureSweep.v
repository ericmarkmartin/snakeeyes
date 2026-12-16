From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Tracing.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage Collection.
From SnakeEyes.Palladium Require Import Language Execution Sequences Decision DecisionWP
  DecisionObject ReturnObject FrameLink FixedFrame ProjectionRoots SequenceImport SequenceSweep
  ProjectionCaller Select SelectUpdate SelectRoots SelectCollect TruthSequence MeasureCaller.

Section Sweep.
  Context `{Countable Id}.
  Variable outside : gmultiset Id.
  Variable limit : Z.
  Variable fault : Id.
  Local Notation model := (sequence_model limit fault).
  Local Notation boundary := (projection_boundary outside fault).
  Local Notation measure := (measured_output limit fault).
  Implicit Types (w : sequence_state Id) (r : api_result Id Id).

  (* Result liveness in the swept heap implies that both relevant
     lookups still yield their pre-sweep entries, even when no
     sequence payload was present. This argument needs no facts
     about unrelated records. *)
  Lemma swept_measure w r :
    live (objects (boundary w r)) (output_identity r) ->
    measure (boundary w r) r = measure w r.
  Proof.
    destruct r as [y|e]; last done.
    intros (d & Hd).
    set rs := projection_roots outside fault y.
    destruct (proj1 (sweep_record (objects w) rs y d) Hd) as [Ho Hmark].
    have Hrows : payloads (storage (boundary w (Returned y))) !! y = payloads (storage w) !! y.
    { destruct (payloads (storage w) !! y) as [row|] eqn:Hrow;
        first by apply (proj2 (swept_row (storage w) rs y row)).
      destruct (payloads (storage (boundary w (Returned y))) !! y) as [other|] eqn:Hnew;
        last done.
      destruct (proj1 (swept_row (storage w) rs y other) Hnew) as [Hbad _]. congruence. }
    change (objects (boundary w (Returned y)) !! y = Some (Some d)) in Hd.
    change (objects w !! y = Some (Some d)) in Ho.
    by rewrite /measured_output /inspect_length /effective_slot Hd Ho /slot_result Hrows.
  Qed.

  Lemma swept_measure_trace w r :
    live (objects (boundary w r)) (output_identity r) ->
    let swept := boundary w r in
    fixed_frame model (start_caller r measure_output) (swept,pending_error r) (measure_cost r)
      (measure w r) (swept,pending_error (measure w r)).
  Proof. intros Hlive. rewrite -(swept_measure w r Hlive). apply measure_trace. Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id), !invGS Σ,
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x y : Id.
  Variable table : gmap Id boolean_method.
  Variable how : connect.
  Local Notation active := (return_model model).
  Local Notation ask := (question limit fault table).
  Local Notation start := (enter [y;x] [] (short_circuit how tt)).
  Local Notation ownership := (operand_ownership outside fault x y γ η).
  Local Notation snapshot := (sequence_snapshot γ η).
  Local Notation dead after out := (candidates (objects after)
    (projection_roots outside fault (output_identity out))).

  (* Thread the exact root ledger from selection through collection
     into the caller. The caller sees the post-test slot even when
     the retired receiver was the object that changed that slot. *)
  Theorem wp_select_then_measure w hd family items :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (hd,Published family items) ->
    test_enabled table w x family ->
    machine_token δ ((w,None),None) -∗ ownership (storage w) -∗ snapshot (storage w) -∗
    decision_wp active (result_query ask) δ start
      (λ status, ∃ answer after, let out := operand_result how x y answer in let swept := boundary after out in
        ⌜ask tt x w answer after ∧ status = result_status out ∧ measure swept out = measure after out⌝ ∗
        machine_token δ ((after,result_channel out),pending_error out) ∗
        snapshot (storage swept) ∗ retired_facts γ (dead after out) ∗
        (∀ ε, machine_token ε (swept,pending_error out) -∗
          program_wp model ε (start_caller out measure_output)
            (measured_post limit fault outside γ η ε swept out)))%I.
  Proof.
    iIntros (Hvalid Hrow Hen) "Ht Hs Hsnap".
    iPoseProof (wp_select_collect outside limit fault x y table w how hd family items γ η δ
      Hvalid Hrow Hen with "Ht Hs Hsnap") as "H".
    iApply (decision_wand with "H"). iIntros (status) "H".
    iDestruct "H" as (r after [Ha Hstatus]) "(Ht & (Hs & Hfault & Hr) & Hsnap & Hretired)".
    iDestruct (sequence_root_live with "Hs Hr") as %Hlive.
    iExists r, after. iFrame "Ht Hsnap Hretired". iSplit.
    { iPureIntro. split; first done. split; first done. by apply swept_measure. }
    iIntros (ε) "Ht". by iApply (wp_measure_output with "[$Hs $Hfault $Hr] Ht").
  Qed.
End Sweep.
