From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup ManagerTrace ManagerSweep GraphBootstrap.

Definition manager_roots `{Countable Id} (policy : manager_policy Id) (script : manager_script Id)
    outer : gmultiset Id := list_to_set_disj (outer :: manager_support policy script).

Section Snapshot.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Local Notation cls := (bound_class policy).
  Local Notation owner := (edit_owner script).
  Local Notation base := (Handlers (None : option Id) []).
  Local Notation trace := (manager_trace policy script).
  Local Notation roots := (manager_roots policy script).
  Implicit Types (h : object_heap Id) (outer x : Id).

  Lemma start_manager_trace h outer x :
    heap_closed h -> is_class h cls -> cls ≠ owner ->
    Forall (live h) (manager_snapshot_roots policy script outer x) ->
    ⊢ |==> ∃ γ η ρ, frame_ticket η base ∗ root γ x ∗
      trace γ η ρ (push_frame (Some outer) base) h (roots outer ⊎ {[+ x +]}) None.
  Proof.
    iIntros (Hclosed Hcls Hne Hlive).
    iMod (bootstrap_graph h ∅ Hclosed) as (γ) "([Hs Hfacts] & _ & _)".
    { intros y Hy. multiset_solver. }
    iMod (acquire_list_roots _ _ _ _ Hlive with "Hs") as "[Hs Hsupport]".
    have Hrs : ∅ ⊎ list_to_set_disj (manager_snapshot_roots policy script outer x) =
      roots outer ⊎ {[+ x +]}.
    { change (∅ ⊎ list_to_set_disj (outer :: x :: manager_support policy script) =
        roots outer ⊎ {[+ x +]}).
      rewrite /manager_roots !list_to_set_disj_cons left_id_L.
      apply gmultiset_eq. intros y. rewrite !multiplicity_disj_union. lia. }
    iEval (rewrite Hrs) in "Hs".
    iEval (rewrite /manager_snapshot_roots list_roots_cons list_roots_cons) in "Hsupport".
    iDestruct "Hsupport" as "(Houter & Hx & Hsupport)".
    iMod new_control as (η) "Hc".
    iMod (push_control η base (Some outer) with "Hc") as "[Hc Hticket]".
    iMod (ghost_var_alloc (None : option Id)) as (ρ) "Hv".
    iModIntro. iExists γ, η, ρ. iFrame "Hticket Hx Hs Hv Hc Hfacts".
    iFrame "Hsupport". rewrite /handler_slots big_sepL_cons.
    iFrame "Houter". by rewrite /push_frame /=.
  Qed.

  Lemma duplicate_manager γ η ρ s h rs x :
    root γ x -∗ trace γ η ρ s h rs None ==∗
    root γ x ∗ root γ x ∗ trace γ η ρ s h (rs ⊎ {[+ x +]}) None.
  Proof.
    iIntros "Hx [Hs Hrest]".
    iMod (root_duplicate with "Hs Hx") as "(Hs & $ & $)". by iFrame.
  Qed.

  Lemma restore_outer_trace γ η ρ h rs outer err :
    trace γ η ρ (push_frame (Some outer) base) h rs err -∗ frame_ticket η base ==∗
    trace γ η ρ base h rs err ∗ root γ outer.
  Proof.
    rewrite !trace_as_thread /indexed_thread /handler_slots big_sepL_cons.
    iIntros "((Hs & He & Hc & Houter & Hr) & Hrest) Hticket".
    iMod (pop_control with "Hc Hticket") as "Hc". by iFrame.
  Qed.
End Snapshot.
