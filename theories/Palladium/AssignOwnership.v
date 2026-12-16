From Stdlib Require Import Bool.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Tracing ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing.
From SnakeEyes.Palladium Require Import Language SequentialWP Phases PhaseWP
  ExpressionTransition StatementSlots WithTailRuns WithTailWP
  StatementLink ManagerAssets SuiteOwnership CatchHeap CatchHeapWP CatchProgram
  NestedCatchSafety AssignProgram AssignTrace AssignSafety AssignSweep.

Local Open Scope nat_scope.

Section Ownership.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable runtime side : link_world -> option nat -> iProp Σ.
  Local Notation fixed := (fixed_slots write_identity catch_table).
  Variable c : write_case.
  Local Notation out := (write_result c).
  Local Notation heap := (write_heap c).
  Local Notation slots := (write_retained c).
  Local Notation accounted := (write_owners c).
  Local Notation keep := (side (write_after c) (local_pending out)).

  (* The slot and output both own a reference on success. There can
     be other roots in the implementation. The pending indicator owns
     the exception root on failure. *)
  Definition slot_owned r :=
    (∃ roots : gmultiset nat, ⌜r = out⌝ ∗ ⌜accounted ⊆ roots⌝ ∗
      ⌜∀ x, write_reply c = Returned x -> 2 ≤ multiplicity x roots⌝ ∗
      tracing_state γ heap roots ∗ list_roots γ slots ∗ keep)%I.

  Theorem write_post_owned :
    exposes_store γ catch_heap [] runtime side -> ∀ r,
    statement_post runtime (root γ) (list_roots γ fixed)
      write_action (write_args c) unlinked r ⊣⊢ slot_owned r.
  Proof.
    intros Hparts r. rewrite (statement_retained _ _ _ _ _ _ _ _ _ Hparts).
    iSplit.
    - iDestruct 1 as (t roots Hstep Hsub) "(Hs & Hrefs & Hside)".
      apply (write_exact c) in Hstep as [-> ->].
      iAssert ⌜∀ x, write_reply c = Returned x -> 2 ≤ multiplicity x roots⌝%I as %Hcount.
      { iPureIntro. intros x Hx. rewrite -(write_return_count c x Hx). exact (Hsub x). }
      iExists roots. by iFrame.
    - iDestruct 1 as (roots -> Hsub _) "(Hs & Hrefs & Hside)".
      iExists (write_after c),roots. iFrame. iSplit; last done.
      iPureIntro. by apply write_exact.
  Qed.

  Definition held_elsewhere (others : gmultiset nat) :=
    bool_decide (initial_current c ∈ mark heap others).
  Definition slot_survives others := keep_initial c || held_elsewhere others.

  Lemma slot_mark others :
    rooted heap (accounted ⊎ others) ->
    initial_current c ∈ mark heap (accounted ⊎ others) <-> slot_survives others = true.
  Proof.
    intros Hr. rewrite (marked_partition _ _ _ _ (catch_closed (write_after c)) Hr)
      initial_mark /slot_survives orb_true_iff /held_elsewhere. by rewrite bool_decide_eq_true.
  Qed.

  (* This is a logical graph update after the statement. The token
     for the interpreter still describes the state at statement exit.
     A concrete collector would also need a corresponding runtime step. *)
  Definition swept_slot r :=
    (∃ others : gmultiset nat,
      let roots := accounted ⊎ others in
      let h := sweep heap roots in
      ⌜r = out⌝ ∗ tracing_state γ h roots ∗ list_roots γ slots ∗ keep ∗
      (if slot_survives others then ⌜live h (initial_current c)⌝
       else retired γ (initial_current c)))%I.

  Theorem sweep_owned_slot r :
    slot_owned r ==∗ swept_slot r.
  Proof.
    iDestruct 1 as (roots -> Hsub _) "(Hs & Hrefs & Hside)".
    have Heq := retained_extras _ _ Hsub.
    remember (roots ∖ accounted) as others in Heq. clear Heqothers. subst roots.
    iDestruct "Hs" as "[Hs Hfacts]".
    iDestruct (trace_valid with "Hs") as %[Hc Hr].
    iMod (trace_sweep γ heap (accounted ⊎ others) with "[$Hs $Hfacts]") as "(Hs & Hdead & _)".
    iModIntro. iExists others. iFrame. iSplit; first done.
    destruct (slot_survives others) eqn:Hkeep.
    - iPureIntro. apply (proj2 (sweep_live _ _ _ Hc Hr)).
      exact (proj1 (mark_exact _ _ Hc Hr _) (proj2 (slot_mark others Hr) Hkeep)).
    - have Hx : live heap (initial_current c).
      { destruct c as [stage caught []].
        - by exists (linked_record 31 false).
        - by eexists. }
      destruct Hx as [d Hd].
      iApply (retired_member γ (candidates heap (accounted ⊎ others))
        (initial_current c) d with "Hdead").
      by rewrite candidate_lookup (slot_mark others Hr) Hkeep.
  Qed.

  Lemma no_other_roots : slot_survives ∅ = keep_initial c.
  Proof.
    apply Bool.eq_true_iff_eq. rewrite -initial_mark -(slot_mark ∅).
    - by rewrite right_id_L.
    - rewrite right_id_L. apply write_roots.
  Qed.

  (* The tuple 36 from the invalid-target example has elements 31
     and 6. A caller holding that tuple keeps 6 alive even on paths
     where no local or result owns 6 anymore. *)
  Lemma retained_by_tuple :
    6 ∉ ({[+ 36 +]} : gmultiset nat) ∧ slot_survives {[+ 36 +]} = true.
  Proof.
    split; first by rewrite gmultiset_elem_of_singleton.
    unfold slot_survives, held_elsewhere. by destruct c as [[] [] []]; vm_compute.
  Qed.
End Ownership.

Section Rule.
  Context {State : Type} `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ State}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable runtime side : link_world -> option nat -> iProp Σ.
  Variable job : list nat -> sequential_job State (local_result nat nat nat).
  Local Notation fixed := (list_roots γ (fixed_slots write_identity catch_table)).

  Theorem wp_slot_owned c :
    exposes_store γ catch_heap [] runtime side ->
    statement_spec runtime (root γ) fixed δ write_action job (write_args c) unlinked -∗
    fixed -∗ list_roots γ (write_args c) -∗ runtime unlinked None -∗
    job_wp δ (job (write_args c)) (slot_owned γ side c).
  Proof.
    iIntros (Hparts) "Hwrite Hf Hxs Hw".
    iApply (sequential_wand with "(Hwrite Hf Hxs Hw)"). iIntros (r) "H".
    by iEval (rewrite (write_post_owned _ _ _ c Hparts r)) in "H".
  Qed.
End Rule.

Section Fixture.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state link_world nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation rt := (managed_runtime γ η δ catch_heap (catch_extra γ) catch_scope).
  Local Notation rest := (after_scope (W:=link_world) η δ catch_scope (λ _,emp%I)).

  Corollary write_owned c :
    list_roots γ (fixed_slots write_identity catch_table) -∗
    list_roots γ (write_args c) -∗ rt unlinked None -∗
    job_wp δ (write_program (write_args c)) (slot_owned γ rest c).
  Proof.
    iApply (wp_slot_owned γ δ rt rest write_program c with "[]").
    - apply (managed_store γ η δ _ _ catch_scope). intros w. by rewrite right_id.
    - iApply (checked_suite_wp γ η δ write_identity write_names write_source write_code
        (write_args c) unlinked write_checked (write_ready γ c)).
  Qed.
End Fixture.
