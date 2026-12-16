From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes
  ContextManager Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Methods
  Size Interop ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  StackWP HandlerAssets Phases PhaseWP PrimitiveJob ManagerControl ManagerStack.
From SnakeEyes.Palladium Require Import ExpressionEntry DispatchFollow ManagerAssets ScopeLoan.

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
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (manager_calls p s config block).
  Local Notation body := (stack_block p s block).
  Local Notation hold := (root γ).
  Local Notation ticket := (frame_ticket η).
  Section Invoke.
  Variable extra : W -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation shared := (physical δ core).
  Local Notation linked t := (call_spec (stack_semantics (p t)) shared hold (stack_call (p t) δ)).

  (* The positional loans are independent of the saved method and
     any result, even if all of them denote a single live object. *)
  Lemma wp_manager_call t f xs w Φ :
    linked t -∗ hold f -∗ positional_refs hold xs -∗ shared w None -∗
    (∀ out u, ⌜call (stack_semantics (p t)) f xs w out u⌝ -∗
      hold f -∗ returned_ref hold out -∗ shared u (pending out) ==∗ Φ out) -∗
    stack_wp (p t) δ (Dispatching f xs []) Φ.
  Proof.
    iIntros "#Hlink Hf Hargs Hstate Hk".
    iPoseProof (dispatch_closed (p t) δ _ core hold with "Hlink") as "#Hcall".
    iPoseProof ("Hcall" $! f xs w with "Hf Hargs Hstate") as "Hrun".
    iApply (sequential_finish (stack_sequence (p t)) δ (Dispatching f xs []) with "Hrun").
    iIntros (out) "H". iDestruct "H" as (u Hstep) "((Hf & Hargs & Hout) & Ht & Hg & Hextra)".
    iMod (return_arguments γ _ _ xs with "Hg Hargs") as "Hg".
    iApply ("Hk" $! out u with "[//] Hf Hout"). by iFrame.
  Qed.

  End Invoke.
  Variable extra : W -> iProp Σ.
  Local Notation managed := (managed_runtime γ η δ heap extra).
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation linked t := (call_spec (stack_semantics (p t)) (physical δ core)
    hold (stack_call (p t) δ)).
  Section Calls.
  Variable loan : handler_stack Id -> W -> iProp Σ.
  Variable kept : handler_stack Id -> iProp Σ.
  Hypothesis Hsplit : scope_split γ η extra loan kept.
  Local Notation service t := (graph_runtime heap γ id (λ w _,loan t w)).
  Local Notation scoped t := (call_spec (stack_semantics (p t)) (physical δ (service t))
    hold (stack_call (p t) δ)).

  (* Only the covered part of the current scope crosses the call.
     Recombine it with the private part in the returned world. *)
  Lemma wp_manager_loan t f xs w Φ :
    scoped t -∗ hold f -∗ positional_refs hold xs -∗ managed t w None -∗
    (∀ out u, ⌜call (stack_semantics (p t)) f xs w out u⌝ -∗
      hold f -∗ returned_ref hold out -∗ managed t u (pending out) ==∗ Φ out) -∗
    stack_wp (p t) δ (Dispatching f xs []) Φ.
  Proof.
    iIntros "#Hlink Hf Hargs [(Ht & Hg & He) Hs] Hk".
    iCombine "He Hs" as "Hboth". iEval (rewrite (Hsplit t w)) in "Hboth".
    iDestruct "Hboth" as "[Hl Hkpt]".
    iApply (wp_manager_call (loan t) t f xs w with
      "Hlink Hf Hargs [$Ht $Hg $Hl]").
    iIntros (out u Hstep) "Hf Hr (Ht & Hg & Hl)".
    iCombine "Hl Hkpt" as "Hboth". iEval (rewrite -(Hsplit t u)) in "Hboth".
    iDestruct "Hboth" as "[He Hs]".
    by iApply ("Hk" with "[//] Hf Hr [$Ht $Hg $He $Hs]").
  Qed.

  Lemma stack_enter_scoped :
    scoped s -∗
    invoke_enter_spec model (managed s) hold (job_binding δ (enter_job jobs)).
  Proof.
    iIntros "#Hlink !>" (f w) "Hf Hw".
    iApply (wp_manager_loan s f [] w with "Hlink Hf [] Hw"); first by rewrite /positional_refs big_sepL_nil.
    iIntros (out u Hstep) "Hf Hout [(Ht & Hg & Hextra) Hs]".
    iMod (graph_release with "Hg Hf") as "Hg". iModIntro. iExists u. iFrame. done.
  Qed.

  Lemma stack_block_scoped :
    (∀ w, live (heap w) block) ->
    scoped s -∗ ContextManager.body_spec (managed s) hold body hold (job_binding δ (block_job jobs)).
  Proof.
    iIntros (Hlive) "#Hlink !>". iIntros (v w) "Hv [(Ht & Hg & Hextra) Hs]".
    iApply (sequential_update (stack_sequence (p s)) δ (Dispatching block [v] [])).
    iMod (graph_acquire _ _ _ _ _ (Hlive w) with "Hg") as "[Hg Hf]". iModIntro.
    iApply (wp_manager_loan s block [v] w with "Hlink Hf [Hv] [Ht Hg Hextra Hs]").
    - by rewrite /positional_refs big_sepL_singleton.
    - by iFrame.
    - iIntros (out u Hstep) "Hf Hout [(Ht & Hg & Hextra) Hs]".
      iMod (graph_release with "Hg Hf") as "Hg". iModIntro. iExists u. iFrame. done.
  Qed.
  End Calls.

  Lemma stack_enter :
    linked s -∗
    invoke_enter_spec model (managed s) hold (job_binding δ (enter_job jobs)).
  Proof. exact (stack_enter_scoped _ _ (retain_scope γ η extra)). Qed.

  Lemma stack_block_proof :
    (∀ w, live (heap w) block) ->
    linked s -∗ ContextManager.body_spec (managed s) hold body hold (job_binding δ (block_job jobs)).
  Proof. exact (stack_block_scoped _ _ (retain_scope γ η extra)). Qed.
End Jobs.
