From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  ReturnObject ReturnUpdate FrameTyping Framing FramedReturn ListPop RelativeIndex RelativePop.
From SnakeEyes.Iris Require Import RootList.
From SnakeEyes.Palladium Require Import Identity PairOperations PairBootstrap Initialization
  FrameLink FrameSafety PopMeasurement ListEdits MeasuredUpdate PopTrace.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Safety FrameBounds FrameExecution PopObserved PopBootstrap.

Section Strengthen.
  Context {W Slot F : Type} `{Countable Id}.
  Variable m : runtime_model W Id Slot F.
  Variable heap : W -> object_heap Id.
  Local Notation machine := (linked_machine m).

  (* Add any property of the concrete terminating run to the result
     recovered from Iris. The original safety proof is unchanged. *)
  Lemma linked_observation p σ (Φ Ψ : outcome Id -> machine_state W Id -> Prop) :
    adequate (Λ := machine) NotStuck p σ (caller_exit heap Φ) ->
    (∀ k out w, linked_run m p σ k out (w,pending_error out) ->
      Φ out (w,pending_error out) -> Ψ out (w,pending_error out)) ->
    adequate (Λ := machine) NotStuck p σ (caller_exit heap Ψ).
  Proof.
    intros Hsafe Hobs. constructor; last exact (adequate_not_stuck _ _ _ _ Hsafe).
    intros threads τ out Hrun.
    destruct (adequate_result _ _ _ _ Hsafe threads τ out Hrun)
      as ([w err] & -> & Hvalid & HΦ).
    have Herr : err = pending_error out by exact (proj1 Hvalid). subst err.
    eexists. split; first done. split; first exact Hvalid.
    apply erased_steps_nsteps in Hrun as (k & κ & Hsteps).
    destruct (linked_prefix_bound m _ _ _ _ _ Hsteps) as (q & υ & Heq & -> & _).
    injection Heq as _ -> _. by apply (Hobs k).
  Qed.
End Strengthen.

Section Safety.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable methods : gmap Id length_slot.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable items contents : list Id.
  Local Notation row hd xs := (hd,Published ListPayload xs).
  Local Notation valid z hd xs := (object_at h z (sequence_record hd (Published ListPayload xs))).
  Variable limit : Z.
  Variable fault : Id.
  Variable fail : bool.
  Variable n : Z.
  Local Notation active := (relative_model limit fault fail).
  Local Notation start := (nested_start h methods x y header target items contents).
  Local Notation program := (Callee (Running [x] (relative_pop n)) (ReturnLength 0)).
  Local Notation observations := (observed_measure limit fault x y header target contents fail items n).
  Local Notation costs := (measured_exit limit fault fail x start header items n).

  Definition measured_result out (σ : machine_state (sequence_state Id) Id) :=
    slots σ.1 = methods ∧ observations methods σ.1 out ∧ ∃ count, costs count out σ.1.

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ bool, !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.

  Theorem measured_pop_safe :
    heap_closed h -> valid x header items -> (x ≠ y -> valid y target contents) ->
    live h fault -> at_index items (pop_index (length items) n) = Some y ->
    adequate (Λ := linked_machine active) NotStuck program (inl ((start,None),None))
      (caller_exit objects measured_result).
  Proof.
    intros Hclosed Hx Hy Hfault Hhit.
    eapply linked_observation with (Φ := λ out σ, observations (slots σ.1) σ.1 out).
    - apply (linked_state_adequacy active objects Σ).
      iIntros (δ ε).
      iMod (bootstrap_nested h methods x y header target items contents fault Σ Hclosed Hx Hy Hfault)
        as (γ η) "(Hroots & Hw & Henv)".
      iModIntro. iExists γ, (sequence_extra fault γ η),
        (with_resource (other_payload γ η x y target contents)
          (initial γ η x header ListPayload items None)),
        (pop_measure_post limit fault fail γ η x y header target items contents n None).
      iFrame "Hroots Hw Henv". iSplit; first done.
      iSplit; first by iPureIntro; apply measured_pop_typed.
      iIntros (after out) "Hw HQ". by iApply (observe_measure with "Hw HQ").
    - intros k out w Hrun Hpost.
      have Hrow := outer_start h methods x y header target items contents.
      have Hslots : slots w = methods by
        exact (measured_slots limit fault fail x start header items n Hrow k out w Hrun).
      rewrite /measured_result /=. split; first done. split; first by rewrite -Hslots.
      exists k. by apply measured_pop_exact.
  Qed.
End Safety.
