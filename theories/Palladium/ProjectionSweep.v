From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Tracing.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage Collection Tracing.
From SnakeEyes.Palladium Require Import Language Execution Sequences ReturnObject Safety
  SequenceImport SequenceSweep ProjectionRoots.

(* This update is a resource transition in the postcondition. In
   particular it does not rewrite Palladium's terminal machine token. *)
Lemma program_update_wand {W Id Slot F : Type} (m : runtime_model W Id Slot F)
    `{!invGS Σ, !ghost_varG Σ (machine_state W Id)} δ p Φ Ψ :
  program_wp m δ p Φ -∗ (∀ v, Φ v ==∗ Ψ v) -∗ program_wp m δ p Ψ.
Proof.
  iIntros "Hwp Hpost".
  iApply (@wp_fupd _ _ Σ (palladium_iris m δ) NotStuck ⊤ p Ψ).
  iApply (program_wand m δ _ _ (λ v, |={⊤}=> Ψ v)%I with "Hwp").
  iIntros (status) "H". iMod ("Hpost" with "H") as "H". done.
Qed.

Section Projection.
  Context `{Countable Id}.
  Variable outside : gmultiset Id.
  Variable fault x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable i : Z.
  Variable w : sequence_state Id.
  Local Notation initial := (storage w).
  Local Notation answer := (item_result fault items i).
  Local Notation returned := (output_identity answer).
  Local Notation rs := (projection_roots outside fault returned).
  Local Notation after := (sweep_sequences initial rs).

  Section Resources.
    Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.

    Lemma prepare_projection :
      heap_closed (objects w) -> consistent initial -> rooted (objects w) outside ->
      live (objects w) fault -> live (objects w) x ->
      ⊢ |==> ∃ γ η, projection_ownership γ η outside fault initial x ∗
        sequence_snapshot γ η initial ∗ ([∗ mset] z ∈ outside, root γ z).
    Proof.
      iIntros (Hclosed Hvalid Houtside Hfault Hx).
      iMod (import_sequences initial outside Hclosed Hvalid Houtside)
        as (γ η) "(Hs & Hsnapshot & Houtside & _)".
      iMod (root_from_sequence _ _ _ _ fault Hfault with "Hs") as "[Hs Hfault]".
      iMod (root_from_sequence _ _ _ _ x Hx with "Hs") as "[Hs Hx]".
      iModIntro. iExists γ, η. by iFrame.
    Qed.

    Context {Slot F : Type} (m : runtime_model (sequence_state Id) Id Slot F).
    Context `{!invGS Σ, !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
    Local Notation active := (return_model m).

    (* The postcondition separates the actual terminal token from
       resources available after an optional collector boundary. *)
    Theorem wp_project_collect γ η δ :
      read_payload m i = item_action fault i ->
      consistent initial -> payloads initial !! x = Some (header,Published family items) ->
      machine_token δ ((w,None),None) -∗ projection_ownership γ η outside fault initial x -∗
      sequence_snapshot γ η initial -∗
      program_wp active δ (Running [x] (project_item i))
        (λ status, ⌜status = result_status answer⌝ ∗
          machine_token δ ((w,result_channel answer),pending_error answer) ∗
          projection_ownership γ η outside fault after returned ∗
          sequence_snapshot γ η after ∗ retired_facts γ (candidates (objects w) rs))%I.
    Proof.
      iIntros (Hread Hvalid Hrow) "Ht Hs Hsnapshot".
      iDestruct (snapshot_row _ _ _ _ _ _ _ Hvalid Hrow with "Hsnapshot") as "[Hpub Hrestore]".
      iPoseProof (wp_project γ η outside fault m δ w _ _ _ _ _ i Hread
        with "Ht Hs Hpub") as "Hwp".
      iApply (program_update_wand with "Hwp").
      iIntros (status) "($ & $ & (Hs & Hfault & Hr) & Hpub)".
      iDestruct ("Hrestore" with "Hpub") as "Hsnapshot".
      iMod (sweep_snapshot with "Hs Hsnapshot") as "(Hs & Hsnapshot & Hdead)".
      iModIntro. by iFrame.
    Qed.
  End Resources.

  (* The returned object or pending exception survives a sweep using
     exactly the outside roots, reserved exception and output root.
     The sweep is not part of the measured instruction sequence. *)
  Definition projection_exit (status : outcome Id)
      (σ : machine_state (result_world (sequence_state Id) Id) Id) :=
    status = result_status answer ∧
    σ = ((w,result_channel answer),pending_error answer) ∧
    heap_closed (sequence_heap after) ∧ consistent after ∧
    live (sequence_heap after) returned ∧ live (sequence_heap after) fault.

  Context {Slot F : Type} (m : runtime_model (sequence_state Id) Id Slot F).
  Definition projectionΣ : gFunctors :=
    #[invΣ; sequencesΣ Id;
      ghost_varΣ (machine_state (result_world (sequence_state Id) Id) Id)].

  Theorem projection_safe :
    read_payload m i = item_action fault i ->
    heap_closed (objects w) -> consistent initial -> rooted (objects w) outside ->
    live (objects w) fault -> payloads initial !! x = Some (header,Published family items) ->
    adequate (Λ := palladium (return_model m)) NotStuck
      (Running [x] (project_item i)) ((w,None),None) projection_exit.
  Proof.
    intros Hread Hclosed Hvalid Houtside Hfault Hrow.
    have Hx : live (objects w) x by eexists; exact (Hvalid _ _ _ Hrow).
    apply (program_state_adequacy _ projectionΣ). iIntros (Hinv δ) "Ht".
    iApply program_update.
    iMod (prepare_projection Hclosed Hvalid Houtside Hfault Hx)
      as (γ η) "(Hs & Hsnapshot & _)".
    iModIntro. iPoseProof (wp_project_collect m γ η δ Hread Hvalid Hrow
      with "Ht Hs Hsnapshot") as "Hwp".
    iApply (program_wand with "Hwp").
    iIntros (status) "(%Hstatus & Ht & (Hs & Hfault & Hr) & _)".
    iDestruct (sequence_root_live with "Hs Hr") as %Hr.
    iDestruct (sequence_root_live with "Hs Hfault") as %He.
    iDestruct "Hs" as "(%Hconsistent & Hs & _)".
    iDestruct (store_closed with "Hs") as %Hheap.
    iExists _. iFrame "Ht". done.
  Qed.
End Projection.
