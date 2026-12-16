From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Tracing.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Typing Sequences Length Items Projection
  SharedReaders ReturnObject ReturnTyping FrameLink FrameExecution FixedFrame ProjectionRoots
  SequenceSweep ProjectionSweep ProjectionCaller.

Definition project_cost {Id} (r : api_result Id Id) :=
  match r with Returned _ => 3 | Raised _ => 1 end.
Definition inspect_cost {Id} (r : api_result Id Id) :=
  match r with Returned _ => 2 | Raised _ => 0 end.

Section Project.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable i : Z.
  Local Notation model := (sequence_model limit fault).
  Local Notation answer := (item_result fault items i).
  Local Notation output := (output_identity answer).
  Local Notation term := (Running [x] (project_item i)).

  (* A client retaining a fraction may use the ordinary typing rule
     without tracking the exact ambient root multiset. *)
  Lemma project_typed `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
      !ghost_varG Σ (machine_state (sequence_state Id) Id),
      !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}
      γ η δ q :
    object_typed model γ δ objects (sequence_extra fault γ η)
      (reader γ η x header family items q) [] (project_item i)
      (read_post γ η x header family items q (λ _ r, r = answer)).
  Proof.
    eapply (return_projection γ η model fault δ _ _ 0 x q header family items i);
      [done|done|apply reader_loan| |].
    - intros Hmiss w. rewrite reader_evidence. iIntros "Hpub". iFrame.
      iPureIntro. by rewrite /item_result Hmiss.
    - intros y Hy. eapply type_return_object with (x := y); first done.
      intros w. rewrite /evidence big_sepL_cons /= left_id.
      iIntros "Hpub". iSplit; first by iPureIntro; rewrite /item_result Hy.
      by iDestruct "Hpub" as "[[$ _] _]".
  Qed.

  Variable w : sequence_state Id.
  Hypothesis Hrow : payloads (storage w) !! x = Some (header,Published family items).

  Lemma project_trace :
    fixed_frame (return_model model) term ((w,None),None) (project_cost answer)
      (result_status answer) ((w,result_channel answer),pending_error answer).
  Proof.
    have Hread := fixed_before_return (item_action fault i) x w answer w
      (λ a b, item_exact _ _ _ _ _ _ _ a b Hrow).
    rewrite /item_result. destruct (at_index items i) as [y|] eqn:Hi;
      rewrite /item_result Hi in Hread.
    - eapply fixed_read; [done|exact Hread|by apply fixed_publish].
    - eapply fixed_read; [done|exact Hread|apply fixed_final].
  Qed.

  Variable outside : gmultiset Id.
  Local Notation after := (projection_boundary outside fault w answer).

  Lemma inspect_trace (r : api_result Id Id) state :
    live (objects state) (output_identity r) ->
    fixed_frame model (start_caller r inspect_output) (state,pending_error r) (inspect_cost r)
      (inspected_result r) (state,pending_error r).
  Proof.
    destruct r as [y|e]; intros Hy; last apply fixed_final.
    eapply fixed_step.
    - eapply CallStep with (x := y) (r := Returned tt) (after := state); done.
    - intros ? ? Hstep. inversion Hstep; subst.
      lazymatch goal with
      | Hcall : invoke_callback _ _ _ _ _ _ |- _ => by destruct Hcall as (_ & -> & ->)
      end.
    - apply fixed_constant.
  Qed.

  Definition projection_behavior (r : api_result Id Id) :=
    r = answer ∧
    adequate (Λ := palladium (return_model model)) NotStuck term ((w,None),None)
      (projection_exit outside fault items i w) ∧
    fixed_frame (return_model model) term ((w,None),None) (project_cost r)
      (result_status r) ((w,result_channel r),pending_error r) ∧
    fixed_frame model (start_caller r inspect_output) (after,pending_error r)
      (inspect_cost r) (inspected_result r) (after,pending_error r).

  (* Take an actual three-step normal execution or one-step miss.
     Apply adequacy to this run to justify the second computation. *)
  Theorem projected_runs :
    heap_closed (objects w) -> consistent (storage w) -> rooted (objects w) outside ->
    live (objects w) fault -> projection_behavior answer.
  Proof.
    intros Hclosed Hvalid Houtside Hfault. split; first done.
    have Hsafe := projection_safe outside fault x header family items i w model eq_refl
      Hclosed Hvalid Houtside Hfault Hrow.
    split; first done. split; first apply project_trace.
    apply inspect_trace.
    have Hrun : frame_steps (return_model model) term ((w,None),None) (project_cost answer)
      (Finished (result_status answer)) ((w,result_channel answer),pending_error answer)
      by apply project_trace.
    have Hexit : projection_exit outside fault items i w (result_status answer)
        ((w,result_channel answer),pending_error answer).
    { apply (adequate_result _ _ _ _ Hsafe []). apply erased_steps_nsteps.
      by exists (project_cost answer), []. }
    by destruct Hexit as (_ & _ & _ & _ & Hlive & _).
  Qed.
End Project.
