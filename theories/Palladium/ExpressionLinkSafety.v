From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Ownership Tracing GraphBootstrap
  Size Methods Interop.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP Expression
  ExpressionMachine ExpressionEffects ExpressionInterop ExpressionEntry ExpressionForward
  ExpressionLink ExpressionTransition.

Section Execution.
  Context {W Frame Native : Type} `{EqDecision Frame, Countable Id}.
  Variable api : expression_runtime W Id.
  Variable code : Id.
  Variable m : call_semantics W Id Id Frame Native.
  Variable key : Frame.
  Variable choose : Id -> list Id -> destination Frame Native.
  Variable heap : W -> object_heap Id.
  Local Notation target := (PythonFrame (Native := Native) key).
  Local Notation table := (Pools (Id := Id) [] []).
  Local Notation machine x := (expression_machine api table [ObjectValue x]).
  Local Notation start := (Evaluating [] [ReadLocal 0; InvokeObject 0]).

  Definition linked_exit f x w (out : api_result Id Id) after :=
    call m f [x] w out after ∧ heap_closed (heap after) ∧
    live (heap after) f ∧ live (heap after) x ∧ live (heap after) (exit_identity out).

  Hypothesis resolves : ∀ f xs w, resolve m f xs w = choose f xs.
  Hypothesis forwards : unary_entry m target (relay m).
  Hypothesis linked : call_object api = call m.
  Hypothesis available : ∀ f x w, resolve m f [x] w = target -> live (heap w) code.

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Local Notation core γ := (graph_runtime heap γ id (λ _ _, (emp%I : iProp Σ))).
  Hypothesis others : ∀ γ δ k, k ≠ target ->
    ⊢ body_spec m (physical δ (core γ)) (root γ) k (call_entry m δ).

  (* Allocate a fresh object store. Use the linked call contract at
     the actual outer entry, then relate its postcondition to the
     actual final state through the machine token. *)
  Theorem linked_forward_safe f x w :
    choose f [x] = target ->
    heap_closed (heap w) -> live (heap w) f -> live (heap w) x ->
    adequate (Λ := machine x) NotStuck start (w,None)
      (λ r τ, ∃ out, r = tagged_exit ObjectValue out ∧ τ.2 = pending out ∧
        linked_exit f x w out τ.1).
  Proof.
    intros Hsel Hclosed Hf Hx.
    apply (frame_entry_adequacy api (forward_body code) Σ f [x] _ _ (linked_exit f x w)
      (lower_forward code x)).
    iIntros (Hinv δ) "Ht".
    rewrite (run_frame_entry _ _ _ _ _ _ _ (lower_forward code x)).
    iApply (sequential_update (expression_sequence api table [ObjectValue x]) δ).
    have Hroots : rooted (heap w) ({[+ f +]} ⊎ {[+ x +]}).
    { intros y Hy. rewrite gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton in Hy.
      by destruct Hy as [->| ->]. }
    iMod (bootstrap_graph _ _ Hclosed Hroots) as (γ) "([Hs _] & _ & Hloans)".
    iEval (rewrite big_sepMS_disj_union !big_sepMS_singleton) in "Hloans".
    iDestruct "Hloans" as "[Hf Hx]".
    iAssert (call_spec m (physical δ (core γ)) (root γ) (linked_forward api code m key choose δ))
      as "#Hlinked".
    { iApply (link_forward _ _ _ _ _ _ resolves forwards _ _ _ linked available).
      iIntros "!>" (k Hneq). by iApply others. }
    iPoseProof ("Hlinked" $! f [x] w with "Hf [Hx] [Ht Hs]") as "Hrun".
    { by rewrite /positional_refs big_sepL_singleton. }
    { iFrame "Ht". iSplitL; last done. iExists _. by iFrame. }
    iModIntro. rewrite -(run_frame_entry api (forward_body code) δ f [x] _ _ (lower_forward code x))
      -(linked_outer api code m key choose δ f [x] _ Hsel).
    iApply (run_wand with "Hrun"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "((Hf & Hx & Hresult) & Ht & Hstate & _)".
    iDestruct "Hstate" as (rs) "[Hs He]".
    iEval (rewrite /positional_refs big_sepL_singleton) in "Hx".
    iDestruct (store_closed with "Hs") as %Hheap.
    iDestruct (root_live with "Hs Hf") as %Hflive.
    iDestruct (root_live with "Hs Hx") as %Hxlive.
    iExists after. iFrame. iAssert (root γ (exit_identity out)) with "[Hresult He]" as "Hr".
    { by destruct out. }
    iDestruct (root_live with "Hs Hr") as %Hr. by iPureIntro.
  Qed.
End Execution.
