From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership RootList Collection
  Tracing GraphBootstrap Size Interop ItemCalls.
From SnakeEyes.Palladium Require Import Language Binding ExpressionGraph ExpressionTransition
  Lockstep TokenAdequacy SequentialWP StackWP DescriptorContract UseResult DispatchFollow.

Section Client.
  Context {Σ : gFunctors} {W X K E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : X -> iProp Σ.
  Variable hold : K -> iProp Σ.
  Variable action : X -> K -> effect W K E.
  Variable read : binding Σ (X * K) (api_result K E).

  Lemma use_relational x k w :
    item_call_spec runtime receiver hold hold action read -∗
    receiver x -∗ hold k -∗ runtime w None -∗
    run (use_result read) (x,k)
      (λ out, ∃ t, ⌜use_action action x k w out t⌝ ∗ receiver x ∗ hold k ∗
        (match out.1 with Some y => hold y | None => emp end) ∗
        success_refs hold out.2 ∗ runtime t (pending out.2)).
  Proof.
    iIntros "#H Hx Hk Hw".
    iApply (run_wand read with "(H Hx Hk Hw)"). iIntros ([y|e]) "Hr".
    - iDestruct "Hr" as (mid Hfirst) "((Hx & Hk & Hy) & Hmid)".
      iApply (run_wand read with "(H Hx Hy Hmid)"). iIntros (r) "Hr".
      iDestruct "Hr" as (after Hnext) "((Hx & Hy & Ho) & Hafter)".
      iExists after. iFrame. iPureIntro. by exists mid.
    - iDestruct "Hr" as (after Hfirst) "((Hx & Hk & _) & Hafter)".
      iExists after. by iFrame.
  Qed.
End Client.

Definition use_roots {Id} (f x k : Id) (out : option Id * api_result Id Id) :=
  f :: x :: k :: exit_identity out.2 :: option_list out.1.

Section Safety.
  Context {W Frame Native C K : Type} `{Countable Id}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable heap : W -> object_heap Id.
  Variable f x k : Id.
  Variable w : W.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Local Notation shared γ δ := (physical δ (graph_runtime heap γ id (extra γ))).
  Local Notation op := (λ a b, call m f [a;b]).
  Local Notation machine := (use_stack p f x).
  Local Notation program := (use_start p f x k).

  (* The second call is typed on the current graph. Its key is an
     independent result root, including when it aliases the first
     key. Every normal and exceptional exit returns those loans. *)
  Theorem follow_graph_safe reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ [f;x;k]) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ `{!invGS Σ} γ δ, ⊢ call_spec m (shared γ δ) (root γ) (stack_call p δ)) ->
    adequate (Λ:=sequential_language machine) NotStuck program (w,None)
      (λ out σ, σ.2 = pending out.2 ∧ use_action op x k w out σ.1 ∧
        heap_closed (heap σ.1) ∧ Forall (live (heap σ.1)) (use_roots f x k out)).
  Proof.
    intros Hclosed Hlive Hinit Hlink.
    apply (token_adequacy (sequential_language machine) Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update machine δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ [f;x;k])) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy. by eapply Forall_forall. }
    iEval (rewrite roots_from_multiset list_roots_app !list_roots_cons) in "Hroots".
    iDestruct "Hroots" as "(Hreserve & Hf & Hx & Hk & _)".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "He". iModIntro.
    iPoseProof (dispatch_closed p δ m _ _ with "[]") as "#Hcall"; first iApply Hlink.
    iPoseProof (pair_service m (shared γ δ) (root γ) f _ op
      (λ _ _ _ _ _ Hrun, Hrun) with "Hcall") as "#Hread".
    iApply (wp_use_result p f x δ k). iApply (run_wand with "[-]").
    - iApply (use_relational _ _ _ _ _ x k w with "Hread Hx Hk [$Hf $Ht $He Hs]").
      by iExists _; iFrame.
    - iIntros (out) "H".
      iDestruct "H" as (v Hrun) "(Hx & Hk & Hy & Hr & Hf & Ht & Hstate & _)".
      iDestruct "Hstate" as (rs) "[Hs Herr]".
      iDestruct (store_closed with "Hs") as %Hheap.
      iAssert (root γ (exit_identity out.2)) with "[Hr Herr]" as "Hout"; first by destruct out.2.
      iDestruct (list_roots_live _ _ _ (use_roots f x k out)
        with "Hs [Hf Hx Hk Hout Hy]") as %Hroots.
      { rewrite /use_roots !list_roots_cons. iFrame. destruct out.1 as [y|];
        by rewrite /list_roots /option_list ?big_sepL_singleton ?big_sepL_nil. }
      iExists (v,pending out.2). by iFrame.
  Qed.
End Safety.
