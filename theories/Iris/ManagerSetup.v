From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing GraphBootstrap
  RootList ExceptionStack ContextFrames ManagerMethods ManagerEdit ManagerGraph.

Definition manager_snapshot_roots {Id} (policy : manager_policy Id) (script : manager_script Id)
    (outer x : Id) :=
  outer :: x :: bound_class policy :: missing_error policy EnterMethod ::
    missing_error policy ExitMethod :: edit_owner script :: edit_value script :: callback_pool script.

(* The bound method class and the editable record require separate
   object facts. The remaining roots may overlap, including any number
   of pending, handled and reserved references to the same exception. *)
Section Bootstrap.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Local Notation cls := (bound_class policy).
  Local Notation owner := (edit_owner script).
  Local Notation base := (Handlers (None : option Id) []).
  Local Notation state := (script_state policy script).
  Implicit Types (h : object_heap Id) (outer x : Id).

  Lemma bootstrap_manager h outer x :
    heap_closed h -> is_class h cls -> cls ≠ owner ->
    Forall (live h) (manager_snapshot_roots policy script outer x) ->
    ⊢ |==> ∃ γ η ρ, frame_ticket η base ∗ root γ x ∗
      state γ η ρ (push_frame (Some outer) base) h None.
  Proof.
    iIntros (Hclosed (d & bases & Hd & Hkind) Hne Hroots).
    have Howner : live h owner.
    { apply (proj1 (Forall_forall _ _) Hroots). rewrite /manager_snapshot_roots. set_solver. }
    destruct Howner as [v Hv].
    have Hcls : records h !! cls = Some d by rewrite /records lookup_omap Hd.
    have Howner : delete cls (records h) !! owner = Some v.
    { by rewrite lookup_delete_ne // /records lookup_omap Hv. }
    iMod (bootstrap_graph h ∅ Hclosed) as (γ) "([Hs Hfacts] & _ & _)".
    { intros y Hy. multiset_solver. }
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Hcls)
      (big_sepM_delete _ _ _ _ Howner)) in "Hfacts".
    iDestruct "Hfacts" as "(Hcls & Howner & _)".
    iMod (acquire_list_roots _ _ _ _ Hroots with "Hs") as "[Hs Hroots]".
    iEval (rewrite /manager_snapshot_roots !list_roots_cons) in "Hroots".
    iDestruct "Hroots" as "(Houter & Hx & Htype & Henter & Hexit & Hedit & Hnew & Hpool)".
    iMod (start_thread γ id h None with "[Hs]") as (η) "Ht".
    { iExists _. by iFrame. }
    iMod (push_handler _ _ _ _ _ _ (Some outer) with "Ht Houter") as "[Ht Hticket]".
    iMod (ghost_var_alloc (None : option Id)) as (ρ) "Hslot".
    iModIntro. iExists γ, η, ρ. iFrame "Hticket Hx".
    rewrite /script_state /method_state manager_thread. iFrame "Ht Hslot".
    iFrame "Htype Henter Hexit Hedit Hnew Hpool".
    iSplitL "Hcls"; [iExists 1%Qp,d,bases|iExists v]; by iFrame.
  Qed.

  Lemma restore_enclosing γ η ρ h outer err :
    state γ η ρ (push_frame (Some outer) base) h err -∗ frame_ticket η base ==∗
    state γ η ρ base h err ∗ root γ outer.
  Proof.
    rewrite /script_state /method_state !manager_thread.
    iIntros "(Ht & Hv & Hextra) Hsaved".
    iMod (pop_handler with "Ht Hsaved") as "[Ht Houter]". by iFrame.
  Qed.

  Lemma reserved_alias γ η ρ s h e :
    e ∈ callback_pool script -> root γ e -∗ state γ η ρ s h (Some e) -∗
    ∃ rs, object_store γ h rs ∗ ⌜3 ≤ multiplicity e rs⌝ ∗
      (object_store γ h rs -∗ root γ e ∗ state γ η ρ s h (Some e)).
  Proof.
    iIntros (Hin) "Houter (Hg & Hv & Hc & Hl & Htype & Hcls & Henter & Hexit &
      Hedit & Howner & Hnew & Hpool)".
    iDestruct "Hg" as (rs) "[Hs He]".
    iDestruct (big_sepL_elem_of_acc _ _ _ Hin with "Hpool") as "[Hr Hrest]".
    iAssert (list_roots γ [e;e;e]) with "[He Houter Hr]" as "Hthree".
    { rewrite /list_roots !big_sepL_cons big_sepL_nil. iSplitL "He"; first iExact "He".
      by iFrame "Houter Hr". }
    iDestruct (list_roots_included with "Hs Hthree") as %Hsub.
    iExists rs. iFrame "Hs". iSplit.
    { iPureIntro. specialize (Hsub e).
      by rewrite !list_to_set_disj_cons list_to_set_disj_nil !multiplicity_disj_union
        multiplicity_singleton_eq multiplicity_empty in Hsub. }
    iIntros "Hs". iEval (rewrite /list_roots !big_sepL_cons) in "Hthree".
    iDestruct "Hthree" as "(Houter & He & Hr & _)".
    iPoseProof ("Hrest" with "Hr") as "Hpool". by iFrame.
  Qed.

  Context `{!Infinite Id}.
  Lemma run_checked_manager γ η ρ s h x :
    root γ x -∗ state γ η ρ s h None ==∗
    state γ η ρ s (manager_run policy script x h).2
      (pending_error (manager_run policy script x h).1).
  Proof.
    iIntros "Hx Hw".
    iMod (execute_script_manager policy script γ η ρ s x h with "Hx Hw") as (out after Hstep) "Hw".
    apply manager_run_exact in Hstep. by rewrite Hstep.
  Qed.

  Lemma nested_manager h outer x :
    heap_closed h -> is_class h cls -> cls ≠ owner ->
    Forall (live h) (manager_snapshot_roots policy script outer x) ->
    ⊢ |==> ∃ γ η ρ, frame_ticket η base ∗
      state γ η ρ (push_frame (Some outer) base) (manager_run policy script x h).2
        (pending_error (manager_run policy script x h).1).
  Proof.
    iIntros (Hclosed Hcls Hne Hroots).
    iMod (bootstrap_manager h outer x Hclosed Hcls Hne Hroots) as (γ η ρ) "(Hs & Hx & Hw)".
    iMod (run_checked_manager with "Hx Hw") as "Hw".
    iModIntro. iExists γ, η, ρ. by iFrame.
  Qed.
End Bootstrap.
