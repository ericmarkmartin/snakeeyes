From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup ManagerTrace.

Section Callbacks.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation owner := (edit_owner script).
  Local Notation resource := (trace_resources policy script γ η).
  Local Notation trace := (manager_trace policy script γ η ρ).
  Local Notation receipt := (with_return (@Some Id)).
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (s : handler_stack Id)
    (err : option Id) (x : Id).
  Local Notation pool := (callback_pool script).
  Local Notation replacement := (edit_value script).
  Local Notation result := (api_result Id Id).

  Lemma trace_edit s h rs x :
    trace s h rs None -∗ run (script_edit script γ) x (λ y,
      ⌜y = x⌝ ∗ trace s (edit_exit script h) rs None)%I.
  Proof.
    iIntros "Hw".
    iDestruct (trace_support_live policy script γ η ρ s h rs None owner with "Hw")
      as %[d Hd]; first by rewrite /manager_support; set_solver.
    iDestruct (trace_support_live policy script γ η ρ s h rs None replacement with "Hw")
      as %Hlive; first by rewrite /manager_support; set_solver.
    iDestruct "Hw" as "(Hs & Hv & Hc & Hr & Hall & Hsupport & %Hvalid)".
    destruct Hvalid as [(v & bases & Hcls & Hkind) Hne].
    have Ho : records h !! owner = Some d by rewrite /records lookup_omap Hd.
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Ho)) in "Hall".
    iDestruct "Hall" as "[Hd Hall]".
    iExists h, rs, d. iFrame "Hs Hd". iSplit; first done.
    iIntros "Hs Hd". iSplit; first done. iFrame "Hs Hv Hc Hr Hsupport". iSplitL.
    - rewrite /group_facts /edit_exit Hd /records omap_insert /= big_sepM_insert_delete.
      by iFrame.
    - iPureIntro. split; last done. exists v, bases. split; last done.
      by rewrite /object_at edit_exit_other //.
  Qed.

  Lemma trace_script_reply {A} s h rs (object : A -> option Id) out :
    (∀ x, reply_target object out = Some x -> x ∈ pool) ->
    trace s h rs None -∗ run (graph_reply γ ρ object) out (λ r,
      ⌜r = out⌝ ∗ reply_root γ object r ∗
      trace s h (with_return object rs r) (pending_error r))%I.
  Proof.
    iIntros (Hpool) "Hw".
    iAssert ⌜∀ x, reply_target object out = Some x -> live h x⌝%I as %Hlive.
    { iIntros (x Hx). iApply (trace_support_live policy script γ η ρ s h rs None x with "Hw").
      specialize (Hpool x Hx). rewrite /manager_support. set_solver. }
    iApply (counted_reply γ ρ id (resource s) object h rs out Hlive with "Hw").
  Qed.

  Lemma trace_object_callback {A} (answer : object_heap Id -> A -> result) s h rs a :
    reply_id (answer h a) ∈ pool -> trace s h rs None -∗
    run (object_callback γ ρ answer) a (λ out, ⌜out = answer h a⌝ ∗
      returned_ref (root γ) out ∗ trace s h (receipt rs out) (pending_error out))%I.
  Proof.
    iIntros (Hpool) "Hw".
    iApply (counted_read γ ρ id (resource s) (λ h a, Some (answer h a)) h rs None
      a (answer h a) _ eq_refl with "Hw"). iIntros "Hw".
    have Ht : ∀ y, reply_target (@Some Id) (answer h a) = Some y -> y ∈ pool.
    { destruct (answer h a); by intros y [= <-]. }
    iPoseProof (trace_script_reply s h rs _ _ Ht with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "(-> & Hr & Hw)". iFrame "Hw".
    iSplit; first done. by destruct (answer h a).
  Qed.

  Lemma trace_scalar_callback {A X} (answer : X -> api_result A Id) s h rs (x : X) :
    reserved_failure pool (answer x) -> trace s h rs None -∗
    run (scalar_callback γ ρ answer) x (λ out,
      ⌜out = answer x⌝ ∗ trace s h rs (pending_error out))%I.
  Proof.
    iIntros (Hpool) "Hw".
    have Ht : ∀ y, reply_target (λ _ : A, None) (answer x) = Some y -> y ∈ pool.
    { destruct (answer x); by intros y [= <-]. }
    iPoseProof (trace_script_reply s h rs _ _ Ht with "Hw") as "H".
    iApply (run_wand (graph_reply γ ρ (λ _ : A, None)) with "H").
    iIntros (out) "($ & _ & Hw)". iEval (rewrite scalar_return) in "Hw". iExact "Hw".
  Qed.
End Callbacks.
