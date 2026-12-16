From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Tracing.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage Collection.
From SnakeEyes.Palladium Require Import Language Execution Sequences Decision DecisionWP
  DecisionSafety DecisionObject ReturnObject FrameLink SequenceImport SequenceSweep
  FixedFrame ProjectionRoots ProjectionSweep ProjectionCaller ProjectionRuns Select SelectUpdate SelectRoots TruthSequence.

(* The collector receives resources from the terminal state. It
   leaves the token describing that state untouched and passes the
   surviving graph to a caller with its own machine token. *)
Lemma decision_update_wand {W Id Slot Label F : Type} (m : runtime_model W Id Slot F)
    (ask : Label -> runtime_action W Id bool)
    `{!invGS Σ, !ghost_varG Σ (machine_state W Id)} δ p Φ Ψ :
  decision_wp m ask δ p Φ -∗ (∀ v, Φ v ==∗ Ψ v) -∗ decision_wp m ask δ p Ψ.
Proof.
  iIntros "Hwp Hpost".
  iApply (@wp_fupd _ _ Σ (decision_iris m ask δ) NotStuck ⊤ p Ψ).
  iApply (decision_wand m ask δ _ _ (λ v, |={⊤}=> Ψ v)%I with "Hwp").
  iIntros (status) "H". iMod ("Hpost" with "H") as "H". done.
Qed.

Section Sweep.
  Context `{Countable Id}.
  Variable outside : gmultiset Id.
  Variable limit : Z.
  Variable fault x y : Id.
  Variable table : gmap Id boolean_method.
  Variable w : sequence_state Id.
  Variable how : connect.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Local Notation model := (sequence_model limit fault).
  Local Notation active := (return_model model).
  Local Notation ask := (question limit fault table).
  Local Notation query := (result_query ask).
  Local Notation start := (enter [y;x] [] (short_circuit how tt)).
  Local Notation initial := (storage w).
  Local Notation answer := (operand_result how x y).
  Local Notation boundary := (projection_boundary outside fault).
  Local Notation dead after out := (candidates (objects after)
    (projection_roots outside fault (output_identity out))).

  Section Continuation.
    Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
      !invGS Σ, !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
    Variable γ : object_names.
    Variable η δ : gname.
    Local Notation ownership := (operand_ownership outside fault x y γ η).
    Local Notation snapshot := (sequence_snapshot γ η).

    Theorem wp_select_collect :
      consistent initial -> payloads initial !! x = Some (hd,Published family items) ->
      test_enabled table w x family ->
      machine_token δ ((w,None),None) -∗ ownership initial -∗ snapshot initial -∗
      decision_wp active query δ start
        (λ status, ∃ r after, let out := answer r in let swept := storage (boundary after out) in
          ⌜ask tt x w r after ∧ status = result_status out⌝ ∗
          machine_token δ ((after,result_channel out),pending_error out) ∗
          projection_ownership γ η outside fault swept (output_identity out) ∗
          snapshot swept ∗ retired_facts γ (dead after out))%I.
    Proof.
      iIntros (Hvalid Hrow Hen) "Ht Hs Hsnap".
      iPoseProof (wp_select outside fault x y γ η model δ limit table how w
        hd family items Hvalid Hrow Hen with "Ht Hs Hsnap") as "H".
      iApply (decision_update_wand with "H"). iIntros (status) "H".
      iDestruct "H" as (r after) "(%Hstep & Ht & (Hs & Hfault & Hr) & Hsnap)".
      iMod (sweep_snapshot with "Hs Hsnap") as "(Hs & Hsnap & Hretired)".
      iModIntro. iExists r, after. by iFrame.
    Qed.

    Context `{!ghost_varG Σ (machine_state (sequence_state Id) Id)}.

    Theorem wp_select_then_inspect :
      consistent initial -> payloads initial !! x = Some (hd,Published family items) ->
      test_enabled table w x family ->
      machine_token δ ((w,None),None) -∗ ownership initial -∗ snapshot initial -∗
      decision_wp active query δ start
        (λ status, ∃ r after, let out := answer r in let swept := boundary after out in
          ⌜ask tt x w r after ∧ status = result_status out⌝ ∗
          machine_token δ ((after,result_channel out),pending_error out) ∗
          snapshot (storage swept) ∗ retired_facts γ (dead after out) ∗
          (∀ ε, machine_token ε (swept,pending_error out) -∗
            program_wp model ε (start_caller out inspect_output)
              (inspected_post outside fault γ η ε swept out)))%I.
    Proof.
      iIntros (Hvalid Hrow Hen) "Ht Hs Hsnap".
      iPoseProof (wp_select_collect Hvalid Hrow Hen with "Ht Hs Hsnap") as "H".
      iApply (decision_wand with "H"). iIntros (status) "H".
      iDestruct "H" as (r after) "(%Hstep & Ht & Hs & Hsnap & Hretired)".
      iExists r, after. iFrame "Ht Hsnap Hretired". iSplit; first done.
      iIntros (ε) "Ht". by iApply (wp_inspect_output with "Hs Ht").
    Qed.
  End Continuation.
  Definition swept_selection (status : outcome Id)
      (σ : machine_state (result_world (sequence_state Id) Id) Id) :=
    ∃ r after, let out := answer r in let swept := boundary after out in
      ask tt x w r after ∧ status = result_status out ∧
      σ = ((after,result_channel out),pending_error out) ∧
      heap_closed (objects swept) ∧ consistent (storage swept) ∧
      live (objects swept) (output_identity out) ∧ live (objects swept) fault ∧
      fixed_frame model (start_caller out inspect_output) (swept,pending_error out)
        (inspect_cost out) (inspected_result out) (swept,pending_error out).

  Theorem selection_collection_safe :
    heap_closed (objects w) -> consistent initial -> rooted (objects w) outside ->
    live (objects w) fault -> live (objects w) y ->
    payloads initial !! x = Some (hd,Published family items) ->
    test_enabled table w x family ->
    adequate (Λ := decision_machine active query) NotStuck start ((w,None),None)
      swept_selection.
  Proof.
    intros Hclosed Hvalid Houtside Hfault Hy Hrow Hen.
    have Hx : live (objects w) x by eexists; exact (Hvalid _ _ _ Hrow).
    apply (decision_state_adequacy _ _ (projectionΣ (Id := Id))). iIntros (Hinv δ) "Ht".
    iApply decision_update.
    iMod (prepare_projection outside fault x w Hclosed Hvalid Houtside Hfault Hx)
      as (γ η) "((Hs & Hfault & Hx) & Hsnapshot & _)".
    iMod (root_from_sequence _ _ _ _ y Hy with "Hs") as "[Hs Hy]".
    iModIntro. iPoseProof (wp_select_collect γ η δ Hvalid Hrow Hen
      with "Ht [$Hs $Hfault $Hx $Hy] Hsnapshot") as "Hwp".
    iApply (decision_wand with "Hwp"). iIntros (status) "H".
    iDestruct "H" as (r after [Ha Hstatus]) "(Ht & (Hs & Hfault & Hr) & _)".
    iDestruct (sequence_root_live with "Hs Hr") as %Hr.
    iDestruct (sequence_root_live with "Hs Hfault") as %He.
    iDestruct "Hs" as "(%Hconsistent & Hs & _)".
    iDestruct (store_closed with "Hs") as %Hheap.
    iExists _. iFrame "Ht". iPureIntro. exists r, after.
    have Hinspect := inspect_trace limit fault (answer r) (boundary after (answer r)) Hr. done.
  Qed.
End Sweep.
