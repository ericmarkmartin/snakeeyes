From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result ExceptionStack ContextManager
  ManagerProfile ManagerScript.
From SnakeEyes.Iris Require Import Contract Ownership RootList ContextFrames ManagerMethods
  GraphReplies Realization.

Section Edit.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation owner := (edit_owner script).
  Local Notation replacement := (edit_value script).
  Local Notation key := (method_name ExitMethod).
  Local Notation pool := (callback_pool script).

  Definition script_resources :=
    (root γ owner ∗ (∃ d, object_fact γ owner 1 d) ∗ root γ replacement ∗ list_roots γ pool)%I.
  Definition script_extra := manager_extra policy γ script_resources.
  Definition script_state := method_state policy γ η ρ script_resources.

  Lemma callback_live s h err x :
    x ∈ pool -> script_state s h err -∗ ⌜live h x⌝.
  Proof.
    iIntros (Hx) "(Hg & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpool)".
    iDestruct "Hg" as (rs) "[Hs _]".
    iDestruct (list_roots_live with "Hs Hpool") as %Hlive.
    iPureIntro. by eapply Forall_forall.
  Qed.

  Definition script_edit : binding Σ Id Id.
  Proof.
    refine {| run := λ x Φ, (∃ h rs d,
      object_store γ h rs ∗ object_fact γ owner 1 d ∗ ⌜live h replacement⌝ ∗
      (object_store γ (edit_exit script h) rs -∗
       object_fact γ owner 1 (put_attribute d key replacement) -∗ Φ x))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (h rs d) "(Hs & Hd & %Hv & H)".
    iExists h, rs, d. iFrame. iSplit; first done.
    iIntros "Hs Hd". iApply "Hk". by iApply ("H" with "Hs Hd").
  Defined.

  Lemma realize_script_edit : realizable script_edit.
  Proof.
    iIntros (x Φ) "H". iDestruct "H" as (h rs d) "(Hs & Hd & %Hv & Hk)".
    iDestruct (object_lookup with "Hs Hd") as %Hd.
    iMod (object_put_attribute γ h rs owner d key replacement Hv with "Hs Hd") as "[Hs Hd]".
    iModIntro. iExists x. iApply ("Hk" with "[Hs] Hd"). by rewrite /edit_exit Hd.
  Qed.

  Lemma run_script_edit s h x :
    script_state s h None -∗ run script_edit x (λ y,
      ⌜y = x⌝ ∗ script_state s (edit_exit script h) None)%I.
  Proof.
    iIntros "(Hg & Hv & Hstack & Hrefs & Hclass & Hd & Hi & Ho & Howner & Hobj & Hr & Hp)".
    iDestruct "Hg" as (rs) "[Hs He]". iDestruct "Hobj" as (d) "Hobj".
    iDestruct (root_live with "Hs Hr") as %Hr.
    iExists h, rs, d. iFrame "Hs Hobj". iSplit; first done. iIntros "Hs Hobj".
    iSplit; first done. iSplitL "Hs He"; first by iExists rs; iFrame.
    iFrame "Hv Hstack Hrefs Hclass Hd Hi Ho Howner Hr Hp". iExists _. done.
  Qed.

  Lemma run_script_reply {A} s h (object : A -> option Id) out :
    (∀ x, reply_target object out = Some x -> x ∈ pool) ->
    script_state s h None -∗
    run (graph_reply γ ρ object) out (λ r,
      ⌜r = out⌝ ∗ reply_root γ object r ∗ script_state s h (pending_error r))%I.
  Proof.
    iIntros (Hpool) "Hw".
    iAssert ⌜∀ x, reply_target object out = Some x -> live h x⌝%I as %Hlive.
    { iIntros (x Hx). iApply (callback_live _ _ _ _ (Hpool x Hx) with "Hw"). }
    iApply (run_graph_reply γ ρ object id (frame_resources γ η script_extra s)
      h out Hlive with "Hw").
  Qed.
End Edit.
