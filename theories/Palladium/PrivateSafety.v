From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionGraph ExpressionTransition
  FrameProjection StackWP StackLink StackGraph.

(* A binding chooses how to represent its private state. The client
   retains an observation of the initial state outside the linked WP.
   It can use the returned representation on either exit to justify a
   property of the actual private effects, including nested effects. *)
Section Safety.
  Context {W Aux Frame Native Other C K Names : Type} `{Countable Id}.
  Variable p : procedures (W*Aux) Id Id Frame Native C K.
  Variable high : call_semantics W Id Id Frame Other.
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors)
    `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state (W*Aux) Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Variable private : Names -> Aux -> iProp Σ.
  Variable observation : Aux -> Aux -> Prop.
  Local Notation low := (stack_semantics p).
  Local Definition private_resources γ ξ :=
    (λ (v : W*Aux) e, (extra γ v.1 e ∗ private ξ v.2)%I).
  Local Notation runtime γ ξ :=
    (graph_runtime (λ v : W*Aux, heap v.1) γ id (private_resources γ ξ)).

  Theorem private_stack_safe f xs w s reserve :
    projects_calls fst (λ _, True) (call high) (call low) ->
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ f :: xs) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (⊢ |==> ∃ ξ, private ξ s ∗ (∀ t, private ξ t -∗ ⌜observation s t⌝)) ->
    (∀ `{!invGS Σ} γ ξ δ,
      ⊢ call_spec low (physical δ (runtime γ ξ)) (root γ) (stack_call p δ)) ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching f xs []) ((w,s),None)
      (λ out σ, σ.2 = pending out ∧
        call low f xs (w,s) out σ.1 ∧
        stack_graph_exit high heap f xs w out σ.1.1 ∧ observation s σ.1.2).
  Proof.
    intros Hproject Hclosed Hlive Hinit Hprivate Hlink.
    apply (linked_stack_safe p low f xs (w,s)
      (λ out v, call low f xs (w,s) out v ∧
        stack_graph_exit high heap f xs w out v.1 ∧ observation s v.2) Σ).
    iIntros (Hinv δ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ f :: xs)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset list_roots_app list_roots_cons) in "Hroots".
    iDestruct "Hroots" as "(Hreserve & Hf & Hxs)".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "He".
    iMod Hprivate as (ξ) "[Hpriv Hobserve]".
    iModIntro. iExists (runtime γ ξ), (root γ). iSplit; first by iApply Hlink.
    iFrame "Hf Hxs He Hpriv". iSplitL "Hs"; first by iExists _; iFrame.
    iIntros (out [u t] Hrun) "Hf Hxs Hout [Hstate [_ Hpriv]]".
    iDestruct ("Hobserve" $! t with "Hpriv") as %Hobs.
    iDestruct "Hstate" as (rs) "[Hs Herr]".
    iDestruct (store_closed with "Hs") as %Hheap.
    iAssert (root γ (exit_identity out)) with "[Hout Herr]" as "Hr"; first by destruct out.
    iDestruct (list_roots_live _ _ _ (exit_identity out :: f :: xs)
      with "Hs [Hr Hf Hxs]") as %Hroots; first by rewrite !list_roots_cons; iFrame.
    destruct (Hproject _ _ _ _ _ Hrun I) as [Hpublic _]. by iPureIntro.
  Qed.
End Safety.
