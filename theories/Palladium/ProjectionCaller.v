From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Tracing Result.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Sequences ReturnObject FrameLink
  ProjectionRoots SequenceImport SequenceSweep ProjectionSweep.

(* The caller inspects a returned object's record. On a miss delivery
   propagates the existing exception without executing the caller. *)
Definition inspect_output : code hook := Call InspectRecord 0 (ReturnConstant 1%Z).
Definition inspected_result {Id} (r : api_result Id Id) : outcome Id :=
  match r with Returned _ => Returned 1%Z | Raised e => Raised e end.

Section Resume.
  Context `{Countable Id}.
  Variable outside : gmultiset Id.
  Variable limit : Z.
  Variable fault : Id.
  Local Notation model := (sequence_model limit fault).
  Implicit Types (r : api_result Id Id) (w : sequence_state Id).

  Definition caller_roots r :=
    match r with
    | Returned _ => outside ⊎ {[+ fault +]}
    | Raised e => projection_roots outside fault e
    end.

  Definition projection_boundary w r :=
    SequenceState (sweep_sequences (storage w) (projection_roots outside fault (output_identity r)))
      (slots w).

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id), !invGS Σ,
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable γ : object_names.
  Variable η : gname.

  Definition inspected_post ε w r (out : outcome Id) : iProp Σ :=
    (⌜out = inspected_result r⌝ ∗ machine_token ε (w,pending_error r) ∗
      sequence_store γ η (storage w) (caller_roots r) ∗
      root γ fault ∗ indicator_root γ id (pending_error r))%I.

  (* The input ledger alone proves the read is enabled. Releasing
     the caller's local at exit consumes exactly its own occurrence. *)
  Lemma wp_inspect_output w r ε :
    projection_ownership γ η outside fault (storage w) (output_identity r) -∗
    machine_token ε (w,pending_error r) -∗
    program_wp model ε (start_caller r inspect_output) (inspected_post ε w r).
  Proof.
    destruct r as [y|e]; iIntros "(Hs & Hfault & Hout) Ht".
    - iDestruct (sequence_root_live with "Hs Hout") as %Hy.
      iApply (wp_call model ε [y] InspectRecord 0 y); first done.
      iExists w. iFrame "Ht". iSplit; first by iPureIntro; exists (Returned tt), w.
      iIntros (r after [_ [-> ->]]) "Ht".
      iModIntro. iApply (wp_constant with "Ht"). iIntros "Ht".
      iMod (release_sequence_root with "Hs Hout") as "Hs".
      have Hbalance : projection_roots outside fault y ∖ {[+ y +]} = caller_roots (Returned y).
      { rewrite /projection_roots /caller_roots. multiset_solver. }
      iEval (rewrite Hbalance) in "Hs". iModIntro. rewrite /inspected_post. by iFrame.
    - iApply program_finished. rewrite /inspected_post. by iFrame.
  Qed.

  Context `{!ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable i : Z.
  Variable w : sequence_state Id.
  Local Notation answer := (item_result fault items i).
  Local Notation after := (projection_boundary w answer).
  Local Notation dead := (candidates (objects w)
    (projection_roots outside fault (output_identity answer))).

  (* The collector changes the graph between machines. Its client
     supplies a token for the second interpreter in the swept world.
     The record permissions and root ledger are threaded from the
     first WP into the second, without a second graph allocation. *)
  Theorem wp_project_then_inspect δ :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published family items) ->
    machine_token δ ((w,None),None) -∗
    projection_ownership γ η outside fault (storage w) x -∗
    sequence_snapshot γ η (storage w) -∗
    program_wp (return_model model) δ (Running [x] (project_item i))
      (λ status, ⌜status = result_status answer⌝ ∗
        machine_token δ ((w,result_channel answer),pending_error answer) ∗
        sequence_snapshot γ η (storage after) ∗ retired_facts γ dead ∗
        (∀ ε, machine_token ε (after,pending_error answer) -∗
          program_wp model ε (start_caller answer inspect_output) (inspected_post ε after answer)))%I.
  Proof.
    iIntros (Hvalid Hrow) "Ht Hs Hsnapshot".
    iPoseProof (wp_project_collect outside fault x header family items i w model γ η δ
      eq_refl Hvalid Hrow with "Ht Hs Hsnapshot") as "Hwp".
    iApply (program_wand with "Hwp"). iIntros (status) "($ & $ & Hs & $ & $)".
    iIntros (ε) "Ht". by iApply (wp_inspect_output after answer ε with "Hs Ht").
  Qed.
End Resume.
