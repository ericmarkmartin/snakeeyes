From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes
  ContextManager Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Methods
  Size Interop ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  StackWP HandlerAssets Phases PhaseWP PrimitiveJob ManagerControl ManagerStack.
From SnakeEyes.Palladium Require Import ManagerAssets ManagerSimple.

Section Jobs.
  Context {W Slot Frame Native C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable block : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (manager_calls p s config block).
  Local Notation body := (stack_block p s block).
  Local Notation hold := (root γ).
  Local Notation managed := (managed_runtime γ η δ heap extra).
  Local Notation ticket := (frame_ticket η).
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation shared := (physical δ core).
  Local Notation linked t := (call_spec (stack_semantics (p t)) shared hold (stack_call (p t) δ)).

  Local Notation attrs := (special_methods config).

  Theorem stack_lookup_direct :
    graph attrs = heap ->
    no_binding_needed config ->
    (∀ which x w, live (heap w) (missing_error config which x w)) ->
    ⊢ method_spec model (managed s) hold (job_binding δ (lookup_job jobs)).
  Proof.
    intros Hheap Hd Hmissing. have Hresponse := direct_binding_exact config p s Hd.
    iIntros "!>" (which x w) "Hx [(Ht & Hg & Hextra) Hs]".
    iApply (wp_perform_effect δ (bind_method model which x) w with "Ht").
    { exists (direct_binding config which x w),w. by apply Hresponse. }
    iIntros (out u Hrun) "Ht". iExists u. iFrame "%".
    apply Hresponse in Hrun as [-> ->]. rewrite /direct_binding.
    destruct (class_field _ _ _ _) as [d|] eqn:Hfield.
    - iDestruct "Hg" as (rs) "[Hstore _]".
      iDestruct (store_closed with "Hstore") as %Hclosed.
      rewrite Hheap in Hfield.
      have Hy : live (heap w) d by eapply class_field_live; eassumption.
      iMod (root_acquire _ _ _ d Hy with "Hstore") as "[Hstore Hd]".
      by iModIntro; iFrame.
    - iMod (graph_acquire _ _ _ _ _ (Hmissing which x w) with "Hg") as "[Hg Herr]".
      iModIntro. iFrame "Ht Hextra Hs Hx". iApply indicator_transfer. by iFrame.
  Qed.

  Theorem stack_test_direct :
    verdict_ready config heap ->
    ⊢ scoped_test_spec model managed hold s (job_binding δ (verdict_job jobs)).
  Proof.
    intros Hready. iIntros "!>" (e obj w) "Hobj [(Ht & Hg & Hextra) Hs]".
    iAssert ⌜live (heap w) obj⌝%I as %Hobj.
    { iDestruct "Hg" as (rs) "[Hstore _]". iApply (root_live with "Hstore Hobj"). }
    destruct (Hready e obj w Hobj) as [Hex Hfinal].
    iApply (wp_perform_effect δ (exit_verdict config e obj) w _ Hex with "Ht").
    iIntros (v u Hrun) "Ht". iExists u. iFrame "%".
    destruct (Hfinal v u Hrun) as [-> Hlive].
    iMod (graph_release with "Hg Hobj") as "Hg".
    destruct v as [b|err]; first by iModIntro; iFrame.
    iMod (graph_acquire _ _ _ _ _ Hlive with "Hg") as "[Hg Herr]".
    iModIntro. iFrame "Ht Hextra Hs". iApply indicator_transfer. by iFrame.
  Qed.
End Jobs.
