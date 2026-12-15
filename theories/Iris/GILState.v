From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ExceptionStack GILState.
From SnakeEyes.Iris Require Import Contract GILScopes.

Section API.
  Context {W I V R : Type} `{Countable Native, Countable T, Countable D,
    !ghost_mapG Σ nat (handler_stack (worker_id Native * gil_mode T))}.
  Variable model : gil_model W Native T I D.
  Variable worker : worker_id Native.
  Variable κ : gname.
  (* The binding accounts for the scheduler, the resources local to
     this worker, and staying outside finalization throughout the call. *)
  Variable runtime : auto_context T -> W -> iProp Σ.
  Variable represents : V -> prior_lock -> Prop.
  Variable borrow : W -> option T -> R -> Prop.
  Implicit Types (ctx : auto_context T) (w : W) (value : V).

  Definition auto_state ctx w : iProp Σ :=
    (scope_control κ worker ctx ∗ runtime ctx w)%I.

  Definition ensure_post ctx w value : iProp Σ :=
    (⌜represents value (lock_on_entry ctx)⌝ ∗ scope_ticket κ worker ctx ∗
       ∃ t after, ⌜ensure_step model worker ctx w t after⌝ ∗
         auto_state (entered_scope ctx t) after)%I.

  Definition ensure_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ ctx w, ⌜auto_valid model worker ctx w⌝ -∗ auto_state ctx w -∗
      run entry tt (ensure_post ctx w))%I.

  Definition release_spec (entry : binding Σ V unit) : iProp Σ :=
    (□ ∀ value ctx t w, ⌜represents value (lock_on_entry ctx)⌝ -∗
       ⌜auto_valid model worker (entered_scope ctx t) w⌝ -∗
       scope_ticket κ worker ctx -∗ auto_state (entered_scope ctx t) w -∗
       run entry value (λ _, ∃ after, ⌜release_step model worker ctx t w after⌝ ∗
         auto_state ctx after))%I.

  Definition this_state_spec (entry : binding Σ unit R) : iProp Σ :=
    (□ ∀ ctx w, ⌜auto_valid model worker ctx w⌝ -∗ auto_state ctx w -∗
       run entry tt (λ p, ⌜borrow w (associated_thread ctx) p⌝ ∗ auto_state ctx w))%I.

  Definition balanced_post ctx w (old : prior_lock) value : iProp Σ :=
    (⌜represents value old⌝ ∗ ∃ after, ⌜balanced_scope model worker ctx w after⌝ ∗
       auto_state ctx after)%I.

  Lemma close_ensured entry ctx w value :
    release_spec entry -∗ ensure_post ctx w value -∗
    run entry value (λ _, balanced_post ctx w (lock_on_entry ctx) value).
  Proof.
    iIntros "#Hrelease (%Hv & Hticket & H)".
    iDestruct "H" as (t during Hentry) "Hs".
    have Hready := proj2 (proj2 Hentry).
    iApply (run_wand with "(Hrelease [//] [//] Hticket Hs)").
    iIntros (u) "H". iDestruct "H" as (after Hexit) "Hs".
    iSplit; first done. iExists after. iFrame. iPureIntro. by exists t, during.
  Qed.

  Lemma close_inner entry ctx t w value :
    release_spec entry -∗ ensure_post (entered_scope ctx t) w value -∗
    run entry value (λ _, ⌜represents value AlreadyHeld⌝ ∗ auto_state (entered_scope ctx t) w)%I.
  Proof.
    iIntros "#Hrelease H".
    iPoseProof (close_ensured with "Hrelease H") as "H". iApply (run_wand with "H").
    iIntros (u) "[%Hv H]". iDestruct "H" as (after Hbalanced) "Hs".
    have -> := balanced_nested _ _ _ _ _ _ Hbalanced. by iFrame.
  Qed.

  Lemma run_balanced ensure release ctx w :
    auto_valid model worker ctx w ->
    ensure_spec ensure -∗ release_spec release -∗ auto_state ctx w -∗
    run ensure tt (λ value, run release value
      (λ _, balanced_post ctx w (lock_on_entry ctx) value)).
  Proof.
    iIntros (Hvalid) "#Hensure #Hrelease Hs".
    iApply (run_wand with "(Hensure [//] Hs)"). iIntros (value) "H".
    iApply (close_ensured with "Hrelease H").
  Qed.

  (* The outer ticket is framed while the inner scope completes. *)
  Lemma run_nested ensure release ctx w :
    auto_valid model worker ctx w ->
    ensure_spec ensure -∗ release_spec release -∗ auto_state ctx w -∗
    run ensure tt (λ outer, run ensure tt (λ inner, run release inner (λ _,
      run release outer (λ _, balanced_post ctx w AlreadyHeld inner)))).
  Proof.
    iIntros (Hvalid) "#Hensure #Hrelease Hs".
    iApply (run_wand with "(Hensure [//] Hs)"). iIntros (outer) "(%Ho & Hticket & H)".
    iDestruct "H" as (t during Hfirst) "Hs". have Hready := proj2 (proj2 Hfirst).
    iApply (run_wand with "(Hensure [//] Hs)"). iIntros (inner) "H".
    iPoseProof (close_inner with "Hrelease H") as "H". iApply (run_wand with "H"). iIntros (u) "[%Hi Hs]".
    iApply (run_wand with "(Hrelease [//] [//] Hticket Hs)").
    iIntros (v) "H". iDestruct "H" as (after Hlast) "Hs".
    iSplit; first done. iExists after. iFrame. iPureIntro. by exists t, during.
  Qed.

  Lemma query_while_ensured entry ctx w value :
    this_state_spec entry -∗ ensure_post ctx w value -∗
    run entry tt (λ p, ⌜represents value (lock_on_entry ctx)⌝ ∗ scope_ticket κ worker ctx ∗
      ∃ t after, ⌜ensure_step model worker ctx w t after⌝ ∗ ⌜borrow after (Some t) p⌝ ∗
        auto_state (entered_scope ctx t) after)%I.
  Proof.
    iIntros "#Hget (%Hv & Hticket & H)".
    iDestruct "H" as (t during Hentry) "Hs". have Hready := proj2 (proj2 Hentry).
    iApply (run_wand with "(Hget [//] Hs)"). iIntros (p) "[%Hp Hs]".
    iSplit; first done. iFrame "Hticket". iExists t, during. by iFrame.
  Qed.
End API.
