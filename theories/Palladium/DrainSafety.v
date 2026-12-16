From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Tracing.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Sequences Length Safety
  ReturnObject ReturnSafety Decision DecisionObject DecisionSafety FrameFacts
  SequenceImport ProjectionRoots ProjectionSweep TruthPriority Select
  DrainProfile DrainResults DrainOwnership DrainTyping.

Section Import.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable fault x : Id.
  Variable hd : sequence_header Id.
  Variable w : sequence_state Id.
  Variable items : list Id.
  Local Notation runtime γ η := (graph_runtime objects γ id (drain_extra γ η fault x hd)).

  (* Only the runtime has the right to mutate the row. Every input,
     including repeated occurrences and aliases of the list itself,
     gets its own root. *)
  Lemma import_drain ys :
    heap_closed (objects w) -> live (objects w) fault -> drain_input x hd w items ->
    Forall (live (objects w)) ys ->
    ⊢ |==> ∃ γ η, list_roots γ (ys ++ [x]) ∗ runtime γ η w None.
  Proof.
    intros Hclosed Hfault (Hvalid & Hrow & Hslot) Hys.
    have Hx : live (objects w) x by eexists; exact (Hvalid _ _ _ Hrow).
    have Hempty : rooted (objects w) ∅ by intros z Hz; multiset_solver.
    iMod (prepare_projection ∅ fault x w Hclosed Hvalid Hempty Hfault Hx)
      as (γ η) "((Hs & Hfault & Hx) & Hsnapshot & _)".
    iDestruct (snapshot_row _ _ _ _ _ _ _ Hvalid Hrow with "Hsnapshot") as "[Hpub _]".
    iDestruct "Hs" as "(_ & Hstore & Hmap)".
    iMod (acquire_list_roots _ _ _ ys Hys with "Hstore") as "[Hstore Hys]".
    iModIntro. iExists γ, η. rewrite list_roots_app /list_roots big_sepL_singleton
      drain_resources state_store. iFrame "Hys Hx".
    iSplitR "Hpub".
    - iExists _. by iFrame.
    - iExists items. by iFrame.
  Qed.
End Import.

Section Execution.
  Context `{Countable Id} {Slot F : Type}.
  Variable m : runtime_model (sequence_state Id) Id Slot F.
  Variable fault x : Id.
  Variable hd : sequence_header Id.
  Variable w : sequence_state Id.
  Variable items : list Id.
  Hypothesis bound : (0 <= maximum m)%Z.
  Hypothesis profile : reads_then_clears m fault x hd.
  Hypothesis closed : heap_closed (objects w).
  Hypothesis reserved : live (objects w) fault.
  Hypothesis ready : drain_input x hd w items.
  Local Notation ask := (count_question m).
  Local Notation final := (tested_world m fault x hd w items).
  Local Notation expected := (guarded_scalar (tested_count m fault items)).
  Local Notation extra γ η := (drain_extra γ η fault x hd).
  Local Notation start ys := (receiver_env ys (known_world x w)).
  Local Definition resources : gFunctors :=
    #[projectionΣ (Id := Id); ghost_varΣ (machine_state (sequence_state Id) Id)].

  Theorem guarded_drain_safe :
    adequate (Λ := decision_machine m ask) NotStuck (enter [x] [] guarded_length) (w,None)
      (λ out σ, out = expected ∧ σ = (final,pending_error expected) ∧ exit_valid objects out σ).
  Proof.
    apply (decision_typed_adequacy m ask objects resources). iIntros (δ).
    iMod (import_drain fault x hd w items [] closed reserved ready (proj2 (Forall_nil _) I))
      as (γ η) "[Hroots Hw]".
    iModIntro. iExists γ, (extra γ η), (start []), (world_result final expected).
    iFrame "Hroots Hw". rewrite receiver_evidence known_world_evidence.
    iSplit; first done. iSplit.
    - iPureIntro. exact (type_guarded_drain m γ η fault x hd w items bound profile ready δ).
    - iSplit; first done. iIntros (after out) "Hw [%Ha %Ho]". subst after out.
      iDestruct (graph_exit objects resources γ (extra γ η) final expected with "Hw") as %Hvalid.
      done.
  Qed.

  Theorem draining_choice_safe how y :
    live (objects w) y ->
    adequate (Λ := decision_machine (return_model m) (result_query ask)) NotStuck
      (enter [y;x] [] (short_circuit how tt)) ((w,None),None)
      (object_exit objects (λ after r, after = final ∧ r = picked_operand m fault x items how y)).
  Proof.
    intros Hy. apply (object_decision_adequacy m ask objects resources); first done.
    iIntros (δ).
    iMod (import_drain fault x hd w items [y] closed reserved ready (proj2 (Forall_singleton _ _) Hy))
      as (γ η) "[Hroots Hw]".
    iModIntro. iExists γ, (extra γ η), (start [y]),
      (world_result final (picked_operand m fault x items how y)).
    iFrame "Hroots Hw". rewrite receiver_evidence known_world_evidence.
    iSplit; first done. iSplit.
    - iPureIntro. exact (type_draining_choice m γ η fault x hd w items profile ready δ how y).
    - iSplit; first done. by iIntros (after r) "_ _ $".
  Qed.
End Execution.
