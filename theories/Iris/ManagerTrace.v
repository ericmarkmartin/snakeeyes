From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup.

Definition manager_support {Id} (policy : manager_policy Id) (script : manager_script Id) :=
  bound_class policy :: missing_error policy EnterMethod :: missing_error policy ExitMethod ::
    edit_owner script :: edit_value script :: callback_pool script.

(* An implementation-side view of the same state. The base multiset
   includes the active handler stack and all temporary results. It
   excludes the pending indicator, whose root is counted separately.
   All record fragments remain available for a later collection. *)
Section Trace.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation cls := (bound_class policy).
  Local Notation owner := (edit_owner script).
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (s : handler_stack Id)
    (err : option Id) (x : Id).
  Local Notation support := (manager_support policy script).
  Local Notation public := (script_state policy script γ η ρ).

  Definition trace_resources s h :=
    (handler_control η s ∗ ([∗ list] e ∈ handler_slots s, indicator_root γ id e) ∗
      group_facts γ (records h) ∗ list_roots γ support ∗
      ⌜is_class h cls ∧ cls ≠ owner⌝)%I.

  Definition manager_trace s := counted_state γ ρ id (trace_resources s).
  Local Notation trace := manager_trace.

  Lemma trace_as_public s h rs err :
    trace s h rs err -∗ public s h err.
  Proof.
    iIntros "(Hs & [Hv He] & Hc & Hr & Hall & Hsupport & %Hvalid)".
    destruct Hvalid as [(d & bases & Hd & Hkind) Hne].
    iEval (rewrite /manager_support /list_roots !big_sepL_cons) in "Hsupport".
    iDestruct "Hsupport" as "(Htype & Henter & Hexit & Hedit & Hnew & Hpool)".
    iDestruct (root_live with "Hs Hedit") as %[v Howner].
    have Hcls : records h !! cls = Some d by rewrite /records lookup_omap Hd.
    have Ho : delete cls (records h) !! owner = Some v.
    { by rewrite lookup_delete_ne // /records lookup_omap Howner. }
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Hcls)
      (big_sepM_delete _ _ _ _ Ho)) in "Hall".
    iDestruct "Hall" as "(Hcls & Howner & _)".
    iSplitL "Hs He"; first by iExists _; iFrame.
    iFrame "Hv Hc Hr Htype Henter Hexit Hedit Hnew Hpool".
    iSplitL "Hcls"; [iExists 1%Qp,d,bases|iExists v]; by iFrame.
  Qed.

  Lemma trace_as_thread s h rs err :
    trace s h rs err ⊣⊢ indexed_thread γ η h (with_indicator rs err) s err ∗
      ghost_var ρ 1 err ∗ group_facts γ (records h) ∗ list_roots γ support ∗
      ⌜is_class h cls ∧ cls ≠ owner⌝.
  Proof.
    iSplit.
    - iIntros "(Hs & [Hv He] & Hc & Hr & Hrest)". by iFrame.
    - iIntros "((Hs & He & Hc & Hr) & Hv & Hrest)". by iFrame.
  Qed.

  Lemma trace_start_handler s h rs e :
    trace s h rs (Some e) -∗ run (begin_handler γ η ρ) e (λ _,
      frame_ticket η s ∗ trace (push_frame (Some e) s) h (rs ⊎ {[+ e +]}) None)%I.
  Proof.
    rewrite trace_as_thread. iIntros "(Ht & Hv & Hrest)".
    iExists h, (rs ⊎ {[+ e +]}), s. iFrame "Ht Hv". iIntros "Ht Hv Hticket".
    rewrite trace_as_thread. by iFrame.
  Qed.

  Lemma finish_roots rs e v :
    restored_roots e v (with_indicator (rs ⊎ {[+ e +]}) (pending_error v)) =
      with_indicator rs (resolved e v).
  Proof. destruct v as [[]|r]; simpl; multiset_solver. Qed.

  Lemma trace_restore_handler s h rs e v :
    frame_ticket η s -∗ trace (push_frame (Some e) s) h (rs ⊎ {[+ e +]}) (pending_error v) -∗
    run (restore_handler γ η ρ) (e,v) (λ _, trace s h rs (resolved e v)).
  Proof.
    rewrite trace_as_thread. iIntros "Hticket (Ht & Hv & Hrest)".
    iExists h, (with_indicator (rs ⊎ {[+ e +]}) (pending_error v)), s.
    iFrame "Hticket Ht Hv". iIntros "Ht Hv".
    iEval (rewrite /= finish_roots) in "Ht".
    rewrite trace_as_thread. by iFrame.
  Qed.

  Lemma trace_drop s h rs err x (Φ : unit -> iProp Σ) :
    root γ x -∗ trace s h (rs ⊎ {[+ x +]}) err -∗
    (trace s h rs err -∗ Φ tt) -∗ run (discard_temporary γ) x Φ.
  Proof. apply (counted_drop γ ρ id (trace_resources s) h rs err x Φ). Qed.

  Lemma trace_support_live s h rs err x :
    x ∈ support -> trace s h rs err -∗ ⌜live h x⌝.
  Proof.
    iIntros (Hin) "(Hs & _ & _ & _ & _ & Hsupport & _)".
    iDestruct (list_roots_live with "Hs Hsupport") as %Hlive. iPureIntro.
    by eapply Forall_forall.
  Qed.
End Trace.
