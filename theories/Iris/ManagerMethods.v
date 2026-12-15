From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Attributes Methods ContextManager
  ExceptionStack ManagerProfile.
From SnakeEyes.Iris Require Import Contract Ownership Allocation ContextManager ContextFrames
  GraphRead GraphHandles GraphIndicator GraphRoots Loan Realization.

Section Methods.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable resources : iProp Σ.
  Local Notation heap := (object_heap Id).
  Local Notation cls := (bound_class policy).
  Local Notation result := (api_result Id Id).

  (* The caller supplies the method class and rooted exception instances
     for both missing-method paths. Callback-specific resources are
     independent of the descriptor machinery. *)
  Definition manager_extra (_ : heap) : iProp Σ :=
    (root γ cls ∗ (∃ q d bases, object_fact γ cls q d ∗ ⌜kind d = ClassBases bases⌝) ∗
     root γ (missing_error policy EnterMethod) ∗ root γ (missing_error policy ExitMethod) ∗
     resources)%I.

  Definition method_state := manager_state γ η ρ id manager_extra.
  Local Notation rest := (λ s, indicator_state ρ (frame_resources γ η manager_extra s)).

  Lemma bound_class_valid s h err :
    method_state s h err -∗ ⌜is_class h cls⌝.
  Proof.
    iIntros "(Hg & _ & _ & _ & _ & Hclass & _)".
    iDestruct "Hg" as (rs) "[Hs _]". iDestruct "Hclass" as (q d bases) "[Hd %Hkind]".
    iDestruct (object_lookup with "Hs Hd") as %Hd. iPureIntro. by exists d, bases.
  Qed.

  Lemma missing_method_live s h err which :
    method_state s h err -∗ ⌜live h (missing_error policy which)⌝.
  Proof.
    iIntros "(Hg & _ & _ & _ & _ & _ & Henter & Hexit & _)".
    iDestruct "Hg" as (rs) "[Hs _]". destruct which.
    - by iApply (root_live with "Hs Henter").
    - by iApply (root_live with "Hs Hexit").
  Qed.

  Lemma method_root_live s h err x :
    method_state s h err -∗ root γ x -∗ ⌜live h x⌝.
  Proof.
    iIntros "[Hg _] Hx". iDestruct "Hg" as (rs) "[Hs _]". by iApply (root_live with "Hs Hx").
  Qed.

  Definition make_bound_method : binding Σ (Id * Id) result.
  Proof.
    refine {| run := λ a Φ, (∃ h rs, object_store γ h rs ∗
      ⌜is_class h cls ∧ live h a.1 ∧ live h a.2⌝ ∗
      (object_store γ (add_wrapper policy h a.1 a.2) (rs ⊎ {[+ wrapper_id h +]}) -∗
       root γ (wrapper_id h) -∗
       object_fact γ (wrapper_id h) 1 (method_record cls a.1 a.2) -∗
       Φ (Returned (wrapper_id h))))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (h rs) "(Hs & %Hlive & H)".
    iExists h, rs. iFrame. iSplit; first done.
    iIntros "Hs Hx Hd". iApply "Hk". by iApply ("H" with "Hs Hx Hd").
  Defined.

  Lemma realize_make_bound : realizable make_bound_method.
  Proof.
    iIntros ([f x] Φ) "H". iDestruct "H" as (h rs) "(Hs & %Hl & Hk)".
    destruct Hl as (Hc & Hf & Hx).
    iMod (object_allocate γ h rs _ (method_record cls f x) (wrapper_fresh h) with "Hs")
      as "[Hs Hd]".
    { eapply record_valid_mono; [apply live_insert|by intros y; apply fresh_class_preserved,
        wrapper_fresh|]. by apply method_record_valid. }
    iDestruct (object_lookup with "Hs Hd") as %Hd.
    iMod (root_acquire _ _ _ _ (ex_intro _ _ Hd) with "Hs") as "[Hs Hm]".
    iModIntro. iExists (Returned (wrapper_id h)). by iApply ("Hk" with "Hs Hm Hd").
  Qed.

  Definition bind_manager_plan : binding Σ (manager_plan Id) result.
  Proof.
    refine {| run := λ plan Φ, match plan with
      | AbsentMethod e => run (graph_raise γ ρ) (Some e) (λ _, Φ (Raised e))
      | DirectMethod f => run (graph_pin γ) (Some f) (λ _, Φ (Returned f))
      | BindFunction f x => run make_bound_method (f,x) Φ
      end |}.
    iIntros ([e|f|f x] Φ Ψ) "H Hk".
    - iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    - by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_bind_manager_plan : realizable bind_manager_plan.
  Proof.
    iIntros ([e|f|f x] Φ) "H".
    - iMod (realize_raise γ ρ (Some e) _ with "H") as (_) "H". by iExists (Raised e).
    - iMod (realize_pin γ (Some f) _ with "H") as (_) "H". by iExists (Returned f).
    - by iApply (realize_make_bound (f,x)).
  Qed.

  Definition lookup_manager :=
    loan_binding (graph_read γ (manager_probe policy)) bind_manager_plan.

  Lemma realize_lookup_manager : realizable lookup_manager.
  Proof. apply realize_loan; [apply realize_read|apply realize_bind_manager_plan]. Qed.

  Definition plan_live h (plan : manager_plan Id) :=
    match plan with
    | AbsentMethod e => live h e
    | DirectMethod f => live h f
    | BindFunction f x => live h f ∧ live h x
    end.

  Lemma classify_method s h which x :
    root γ x -∗ method_state s h None -∗
    ⌜∃ plan, manager_probe policy h (which,x) = Some plan ∧ plan_live h plan⌝.
  Proof.
    iIntros "Hx Hw".
    iDestruct (current_closed γ id (rest s) with "Hw") as %Hclosed.
    iDestruct (method_root_live with "Hw Hx") as %Hx.
    iDestruct (missing_method_live s h None which with "Hw") as %He.
    iPureIntro. rewrite /manager_probe /=.
    destruct (class_field h (parent_order policy) x (method_name which)) as [f|] eqn:Hf.
    - have Hlive := class_field_live h _ _ _ _ Hclosed Hf.
      destruct (function_slot policy h f); eexists; split; [done|done|done|done].
    - by eexists.
  Qed.

  Lemma run_manager_plan s h plan :
    plan_live h plan -> method_state s h None -∗
    run bind_manager_plan plan (λ out, ∃ after,
      ⌜bind_plan policy plan h out after⌝ ∗ returned_ref (root γ) out ∗
      method_state s after (pending_error out))%I.
  Proof.
    iIntros (Hlive) "Hw". destruct plan as [e|f|f x].
    - iPoseProof (graph_raise_spec γ ρ id (frame_resources γ η manager_extra s)
        h None e Hlive with "Hw") as "H".
      iApply (run_wand (graph_raise γ ρ) with "H"). iIntros (_) "Hw". iExists h. by iFrame.
    - iDestruct "Hw" as "[Hg Hr]". iDestruct "Hg" as (rs) "[Hs He]".
      iApply (run_pin γ _ _ _ _ Hlive with "Hs"). iIntros "Hs Hf".
      iExists h. iSplit; first done. iFrame "Hf Hr". iExists _. by iFrame.
    - iDestruct (bound_class_valid with "Hw") as %Hcls.
      iDestruct "Hw" as "[Hg Hr]". iDestruct "Hg" as (rs) "[Hs He]".
      iExists h, rs. iFrame "Hs". iSplit; first done.
      iIntros "Hs Hm _". iExists (add_wrapper policy h f x). iSplit; first done.
      iFrame "Hm Hr". iExists _. by iFrame.
  Qed.

  Variable enter : Id -> heap -> result -> heap -> Prop.
  Variable exit : Id -> exit_arguments Id Id -> heap -> result -> heap -> Prop.
  Variable test : Id -> Id -> heap -> api_result bool Id -> heap -> Prop.

  Lemma lookup_manager_spec s :
    ⊢ method_spec (graph_manager policy enter exit test) (method_state s) (root γ) lookup_manager.
  Proof.
    iIntros "!>" (which x h) "Hx Hw".
    iDestruct (classify_method s h which x with "Hx Hw") as %(plan & Hp & Hlive).
    iApply (read_current_graph γ id (rest s) (manager_probe policy) _ _ _ _ _ Hp with "Hw").
    iIntros "Hw". iPoseProof (run_manager_plan s h plan Hlive with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hout Hw]". iExists after. iFrame.
    iPureIntro. by apply (manager_probe_exact policy enter exit test h which x plan out after Hp).
  Qed.
End Methods.
