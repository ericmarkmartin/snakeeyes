From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack
  ContextManager Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Methods Size Interop
  ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP StackWP ExpressionEntry
  HandlerAssets Phases PhaseWP PrimitiveJob StageJob ManagerStack ManagerAssets ManagerCalls
  ScopeLoan ManagerSimple VerdictResult VerdictJob.

Section Conversion.
  Context {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable select_method : Id -> (Id + bool).
  Variable classify : Id -> option bool.
  Variable bad : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation hold := (root γ).
  Local Notation state := (managed_runtime γ η δ heap extra).
  Local Notation convert := (decode_verdict classify bad).
  Hypothesis Hbad : ∀ w, live (heap w) bad.

  (* The error branch transfers a fresh root for the diagnostic.
     The returned object can be the current handler itself. It is
     discharged before the target, even in the invalid-result case. *)
  Lemma release_verdict t raw w :
    returned_ref hold raw -∗ state t w (pending raw) -∗
    job_wp δ (primitive_job (finish_test classify bad raw)) (λ v,
      ⌜v = convert raw⌝ ∗ state t w (pending v)).
  Proof.
    iIntros "Hraw [(Ht & Hg & He) Hs]".
    iApply (wp_primitive _ _ (w,pending raw) with "Ht").
    { exists (convert raw),(w,pending (convert raw)). done. }
    iIntros (v τ [_ [-> ->]]) "Ht".
    destruct raw as [x|e]; last by iModIntro; iFrame.
    cbn [decode_verdict].
    destruct (classify x) as [b|].
    - iMod (graph_release with "Hg Hraw") as "Hg". by iModIntro; iFrame.
    - iMod (graph_acquire _ _ _ _ _ (Hbad w) with "Hg") as "[Hg Herr]".
      iMod (graph_release with "Hg Hraw") as "Hg". iModIntro.
      iFrame "Ht He Hs". iSplit; first done. iApply indicator_transfer. by iFrame.
  Qed.

  Variable loan : handler_stack Id -> W -> iProp Σ.
  Variable kept : handler_stack Id -> iProp Σ.
  Hypothesis Hsplit : scope_split γ η extra loan kept.
  Local Notation core t := (graph_runtime heap γ id (λ w _,loan t w)).
  Local Notation scoped t := (call_spec (stack_semantics (p t)) (physical δ (core t))
    hold (stack_call (p t) δ)).
  Hypothesis Hlive : ∀ obj f w, select_method obj = inl f -> live (heap w) obj -> live (heap w) f.

  Theorem scoped_test_call {Slot} (model : context_model W Id Slot Id) s :
    test_exit_result model = slot_test p s select_method classify bad ->
    (□ ∀ t, scoped t) -∗
    scoped_test_spec model state hold s (job_binding δ (test_job p s select_method classify bad)).
  Proof.
    iIntros (Hslot) "#Hcalls !>". iIntros (e obj w) "Hx [(Ht & Hg & He) Hs]".
    rewrite Hslot /slot_test /job_binding /run /test_job.
    destruct (select_method obj) as [f|b] eqn:Hf.
    - iApply wp_bind_job. iApply (sequential_update (stack_sequence (p (push_frame (Some e) s)))
        δ (Dispatching f [obj] [])).
      iAssert ⌜live (heap w) obj⌝%I as %Hx.
      { iDestruct "Hg" as (rs) "[Hstore _]". iApply (root_live with "Hstore Hx"). }
      iMod (graph_acquire _ _ _ _ _ (Hlive obj f w Hf Hx) with "Hg") as "[Hg Hf]".
      iModIntro. iPoseProof ("Hcalls" $! (push_frame (Some e) s)) as "#Hcall".
      iApply (wp_manager_loan p γ η δ heap extra loan kept Hsplit _ f [obj] w
        with "Hcall Hf [Hx] [Ht Hg He Hs]").
      { by rewrite /positional_refs big_sepL_singleton. }
      { by iFrame. }
      iIntros (raw u Hrun) "Hf Hraw Hw". iModIntro.
      iPoseProof (release_verdict _ _ _ with "Hraw Hw") as "Hd".
      iApply (sequential_finish with "Hd").
      iIntros (v) "[%Heq [(Ht & Hg & He) Hs]]". subst v.
      iMod (graph_release with "Hg Hf") as "Hg". iModIntro.
      iExists u. iSplit; last by iFrame. iPureIntro. apply checked_result. by exists raw.
    - iApply (wp_perform_effect δ (succeed b) w with "Ht").
      { by exists (Returned b),w. }
      iIntros (out v [-> ->]) "Ht".
      iMod (graph_release with "Hg Hx") as "Hg". iModIntro. iExists w. by iFrame.
  Qed.
End Conversion.
