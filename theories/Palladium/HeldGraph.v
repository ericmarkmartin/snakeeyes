From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing Collection Interop CallStack.
From SnakeEyes.Iris Require Import Ownership RootList GraphBootstrap Collection Tracing
  Reference Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionGraph ExpressionTransition
  Lockstep TokenAdequacy SequentialWP Phases PhaseWP StackWP StoredRelease HeldCalls HeldWP.

(* A failed invocation leaves the return input in the frame. The
   exception indicator has its own independent root on that branch. *)
Definition held_values {Id} (x : Id) (out : Held.answer Id Id) :=
  match out.2 with
  | Returned y => y :: out.1
  | Raised e => e :: x :: out.1
  end.

Definition held_inventory {Id} pins x (calls : list (Held.request Id)) out :=
  pins ++ Held.inputs calls ++ held_values x out.

Section Ledger.
  Context `{Countable Id}.

  Definition survives_sweep (h : object_heap Id) (xs : list Id) :=
    heap_closed h ∧ Forall (live h) xs ∧
    ∀ ledger, rooted h ledger -> list_to_set_disj xs ⊆ ledger ->
      Forall (live (sweep h ledger)) xs.

  Context `{!objectsG Σ Id}.

  Lemma frame_survives γ h ledger xs :
    object_store γ h ledger -∗ list_roots γ xs -∗
    ⌜list_to_set_disj xs ⊆ ledger ∧ survives_sweep h xs⌝.
  Proof.
    iIntros "Hs Hxs".
    iDestruct (list_roots_included with "Hs Hxs") as %Hsub.
    iDestruct (list_roots_live with "Hs Hxs") as %Hlive.
    iDestruct (store_closed with "Hs") as %Hheap.
    iPureIntro. do 3 (split; first done).
    intros other Hrooted Hcover. apply Forall_forall. intros y Hy.
    apply (proj2 (sweep_live _ _ y Hheap Hrooted)), ReachRoot.
    rewrite -elem_of_list_to_set_disj in Hy. by multiset_solver.
  Qed.

  (* The entry point needs one live root per distinct input. Every
     occurrence acquires its own loan, including a repeated argument
     and the return value when it aliases an ordinary input. *)
  Lemma frame_loans γ h ledger pins xs :
    covered_by pins xs ->
    object_store γ h ledger -∗ list_roots γ pins ==∗
    object_store γ h (ledger ⊎ list_to_set_disj xs) ∗ list_roots γ pins ∗ list_roots γ xs.
  Proof.
    iIntros (Hcover) "Hs Hpins".
    iDestruct (list_roots_live with "Hs Hpins") as %Hlive.
    iMod (acquire_list_roots _ _ _ xs with "Hs") as "[Hs Hxs]".
    { apply Forall_forall. intros y Hy. rewrite Forall_forall in Hlive. by apply Hlive,Hcover. }
    by iFrame.
  Qed.
End Ledger.

Section Safety.
  Context {W Frame Native C K : Type} `{Countable Id}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable heap : W -> object_heap Id.

  Definition held_exit pins x calls w out (σ : W * option Id) :=
    σ.2 = Held.status out ∧ Held.execute (call m) x calls [] w out σ.1 ∧
    survives_sweep (heap σ.1) (held_inventory pins x calls out).

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Local Notation rt γ := (graph_runtime heap γ id (extra γ)).
  Variable x : Id.
  Variable calls : list (Held.request Id).
  Local Notation client := (Held.job p x calls []).
  Local Notation machine := (job_machine client).

  Theorem held_graph_safe pins w reserve :
    heap_closed (heap w) -> Forall (live (heap w)) (reserve ++ pins) ->
    covered_by pins (x::Held.inputs calls) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ `{!invGS Σ} γ δ, ⊢ call_spec m (physical δ (rt γ)) (root γ) (stack_call p δ)) ->
    adequate (Λ:=sequential_language machine) NotStuck (job_start client) (w,None)
      (held_exit pins x calls w).
  Proof.
    intros Hclosed Hlive Hcover Hinit Hlink.
    apply (token_adequacy (sequential_language machine) Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update machine δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ pins)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy. by eapply Forall_forall. }
    iEval (rewrite roots_from_multiset list_roots_app) in "Hroots".
    iDestruct "Hroots" as "[Hreserve Hpins]".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "Hextra".
    iMod (frame_loans _ _ _ _ _ Hcover with "Hs Hpins") as "(Hs & Hpins & Hargs)".
    iEval (rewrite list_roots_cons) in "Hargs".
    iDestruct "Hargs" as "[Hx Hin]". iModIntro.
    iApply (sequential_wand with "[-Hpins]").
    - iApply (wp_held p m δ (rt γ) (root γ) x calls [] w with "[] Hx Hin [] [$Ht $Hextra Hs]").
      + by iApply Hlink.
      + by rewrite /positional_refs big_sepL_nil.
      + by iExists _; iFrame.
    - iIntros (out) "H".
      iDestruct "H" as (u Hrun) "(Hown & Hin & Hlocals & Ht & Hstate & _)".
      iDestruct "Hstate" as (ledger) "[Hs Herr]".
      iDestruct (frame_survives _ _ _ (held_inventory pins x calls out)
        with "Hs [Hpins Hin Hown Hlocals Herr]") as %[_ Hsafe].
      { rewrite /held_inventory !list_roots_app. iFrame "Hpins Hin".
        destruct out as [saved [y|e]]; cbn [held_values held_owner Held.status pending fst snd];
          rewrite !list_roots_cons; by iFrame. }
      iExists (u,Held.status out). by iFrame.
  Qed.
End Safety.
