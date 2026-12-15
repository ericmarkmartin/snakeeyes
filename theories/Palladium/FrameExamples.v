From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Initialization ReturnObject ReturnTyping ReturnCalls ReturnSequences FrameLink FrameTyping
  FrameSafety Handling.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import CheckGraph.
From SnakeEyes.Palladium Require Import FrameSequences FrameBounds Examples ReturnExamples
  Callbacks Measurements Tactics.

Definition frame_exampleΣ : gFunctors := #[return_exampleΣ; ghost_varΣ bool].
Local Notation model := example_model.
Local Notation start h items := (sequence_start h 3 receiver_header ListPayload items).
Local Notation known := (Some StoredLength).

Definition frames_safe h items body next φ :=
  adequate (Λ := linked_machine model) NotStuck
    (Callee (Running [3] body) next) (inl ((start h items,None),None)) (caller_exit objects φ).

Lemma derive_frames h items body next
    (Q : object_names -> gname -> postcondition frame_exampleΣ (sequence_state nat) nat) φ :
  heap_closed h -> object_at h 3 (sequence_record receiver_header (Published ListPayload items)) ->
  live h 5 ->
  (∀ γ η δ ε, linked_typed model γ δ ε objects (sequence_extra 5 γ η)
    (initial γ η 3 receiver_header ListPayload items known) body next (Q γ η)) ->
  (∀ γ η after out,
    graph_runtime objects γ id (sequence_extra 5 γ η) after (pending_error out) -∗
    Q γ η after out -∗ ⌜φ out (after,pending_error out)⌝) ->
  frames_safe h items body next φ.
Proof.
  apply (linked_sequence_adequacy 100%Z 5 h 3 receiver_header ListPayload items
    frame_exampleΣ body next Q φ).
Qed.

Definition final_list items γ η : postcondition frame_exampleΣ (sequence_state nat) nat :=
  λ w out, (⌜out = Returned 1%Z⌝ ∗
    evidence (aliases γ η 3 receiver_header ListPayload items known) w)%I.

Definition appended_exit (out : outcome nat) (σ : machine_state (sequence_state nat) nat) :=
  out = Returned 1%Z ∧
    payloads (storage σ.1) !! 3 = Some (receiver_header,Published ListPayload [3]) ∧
    object_at (objects σ.1) 3 (sequence_record receiver_header (Published ListPayload [3])).

(* The callee reads and detaches the self-edge. The caller receives
   the very same list with length zero, uses the exclusive permission
   to append itself again, and returns the fresh measurement. *)
Example caller_restores_self_edge :
  frames_safe self_heap [3] (take_item 0)
    (measure_twice AppendSelf (ReturnScalar 0)) appended_exit.
Proof.
  eapply derive_frames with (Q := final_list [3]);
    [apply check_closed_exact; done|done|apply check_live_exact; done| |].
  - intros γ η δ ε. apply take_then; last done.
    intros y Hy. change (Some 3 = Some y) in Hy. injection Hy as <-.
    exists (initial γ η 3 receiver_header ListPayload [] known). split; first done. split.
    + eapply measure_append; first done. palladium_step. iIntros (w) "Henv". by iFrame.
    + intros w. rewrite /evidence /initial big_sepL_singleton. by iIntros.
  - iIntros (γ η after out) "Hw [%Hout Henv]". subst out.
    iEval (rewrite alias_evidence) in "Henv". iDestruct "Henv" as "[Hpub _]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    iPureIntro. split; first done. split; first done. by apply Hvalid.
Qed.

Definition inspect_result := Call InspectRecord 0 (ReturnConstant 1).

(* InspectRecord is enabled only for a live object. There are no
   remaining receiver edges to the detached item when it executes. *)
Example caller_inspects_detached :
  frames_safe (starting_heap ListPayload) receiver_items (take_item 0) inspect_result
    (λ out _, out = Returned 1%Z).
Proof.
  eapply derive_frames with (Q := λ _ _, observed (λ out, out = Returned 1%Z));
    [apply check_closed_exact; done|done|apply check_live_exact; done| |by iIntros (γ η w out) "_ $"].
  intros γ η δ ε. apply take_then; last done.
  intros y Hy. exists [(y,unknown)]. split; first done. split.
  - eapply continue_inspection; first reflexivity.
    apply TyConstant. by iIntros (w) "_".
  - intros w. rewrite /evidence big_sepL_singleton. by iIntros "_".
Qed.

(* Quantifying over next proves that the caller is bypassed. *)
Example failed_callee_skips_caller next :
  frames_safe (starting_heap ListPayload) receiver_items (take_item 2) next
    (λ out σ, out = Raised 5 ∧ σ.2 = Some 5).
Proof.
  eapply derive_frames with (Q := λ _ _, observed (λ out, out = Raised 5));
    [apply check_closed_exact; done|done|apply check_live_exact; done| |].
  - intros γ η δ ε. apply take_then; first done. by iIntros (_ w) "_".
  - by iIntros (γ η w out) "_ %Hout"; subst out.
Qed.

(* The same exception identity can be an ordinary return value or a
   propagated error. One program runs the second frame. The other
   bypasses any possible continuation. *)
Definition catching (on_error : code (result_call hook)) :=
  TryCall (Invoke AbortCall) 0 (ReturnObject 0) on_error.

Definition object_answer (expected : api_result nat nat)
    (_ : sequence_state nat) (out : api_result nat nat) : iProp frame_exampleΣ :=
  ⌜out = expected⌝%I.

Example caller_gets_caught_exception :
  frames_safe (starting_heap ListPayload) receiver_items
    (catching (ReturnObject 0)) inspect_result
    (λ out σ, out = Returned 1%Z ∧ σ.2 = None).
Proof.
  eapply derive_frames with (Q := λ _ _, observed (λ out, out = Returned 1%Z));
    [apply check_closed_exact; done|done|apply check_live_exact; done| |].
  - intros γ η δ ε. split; first done. exists (object_answer (Returned 5)). split.
    + eapply try_return; [apply always_fails|reflexivity|done|]. intros _.
      apply type_return_object with (x := 5); first done. by iIntros (w) "_".
    + split; last by iIntros (w e) "%He"; discriminate.
      iIntros (w y) "Hw %Hy". injection Hy as ->.
      iExists [(5,unknown)]. iFrame "Hw". iSplit; first done. iSplit.
      * iPureIntro. eapply continue_inspection; first reflexivity.
        apply TyConstant. by iIntros (w') "_".
      * by rewrite /evidence big_sepL_singleton.
  - by iIntros (γ η w out) "_ %Hout"; subst out.
Qed.

Example reraised_skips_caller next :
  frames_safe (starting_heap ListPayload) receiver_items
    (catching (RaiseLocal 0)) next (λ out σ, out = Raised 5 ∧ σ.2 = Some 5).
Proof.
  eapply derive_frames with (Q := λ _ _, observed (λ out, out = Raised 5));
    [apply check_closed_exact; done|done|apply check_live_exact; done| |].
  - intros γ η δ ε. split; first done. exists (object_answer (Raised 5)). split.
    + eapply try_return; [apply always_fails|reflexivity|done|]. intros _.
      apply return_raise with (e := 5); [done|done|by iIntros (w) "_ _"|by iIntros (w) "_"].
    + split; first by iIntros (w y) "_ %Hy"; discriminate.
      by iIntros (w e) "%He"; injection He as ->.
  - by iIntros (γ η w out) "_ %Hout"; subst out.
Qed.

Example caller_self_completes :
  ∃ k σ, k <= 10 ∧
    language.nsteps (Λ := linked_machine model) k
      ([Callee (Running [3] (take_item 0)) (measure_twice AppendSelf (ReturnScalar 0))],
        inl ((start self_heap [3],None),None)) []
      ([linked_value (Returned 1%Z)],inr σ) ∧
    σ.2 = None ∧
    object_at (objects σ.1) 3 (sequence_record receiver_header (Published ListPayload [3])).
Proof.
  destruct (linked_completion model _ _ _ caller_restores_self_edge)
    as (k & v & υ & Hbound & Hrun & σ & -> & [Hpending _] & -> & _ & Hobj).
  exists k, σ. split; first exact Hbound. by split.
Qed.
