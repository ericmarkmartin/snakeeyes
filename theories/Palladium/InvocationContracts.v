From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects ItemCalls Interop.
From SnakeEyes.Palladium Require Import Invocation.

Section Specification.
  Context {W Id E Frame Native F N : Type} {Σ : gFunctors}.
  Variable original : call_semantics W Id E Frame Native.
  Variable implementation : call_semantics W Id E F N.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable entry : binding Σ (Id * list Id) (api_result Id E).

  (* Keep the binding and ownership obligations exactly as supplied by
     the implementation proof. Inclusion of finite results by itself
     cannot manufacture such a proof for a possibly stuck callee. *)
  Lemma refine_call_spec :
    (∀ f xs w out after, call implementation f xs w out after -> call original f xs w out after) ->
    call_spec implementation runtime hold entry -∗
    call_spec original runtime hold entry.
  Proof.
    iIntros (Hsub) "#H". iIntros "!>" (f xs w) "Hf Hxs Hw".
    iApply (run_wand with "(H Hf Hxs Hw)"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hrun) "[Hrefs Hw]". iExists after.
    iFrame. iPureIntro. by apply Hsub.
  Qed.
End Specification.

Section Dispatch.
  Context {W Id E Frame Native A B C D : Type} {Σ : gFunctors}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable test : invocation_guard W Id Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Local Notation original := (stack_semantics (mixed choose python native)).
  Local Notation optimized := (stack_semantics (mixed (checked_dispatch choose test) python native)).
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable entry : binding Σ (Id * list Id) (api_result Id E).

  Lemma checked_call_spec :
    invocation_evidence choose test python native (call original) ->
    call_spec optimized runtime hold entry -∗
    call_spec original runtime hold entry.
  Proof. intros H. apply refine_call_spec. by apply checked_refines. Qed.

  Lemma checked_call_spec_equiv :
    invocation_evidence choose test python native (call original) ->
    invocation_evidence choose test python native (call optimized) ->
    call_spec optimized runtime hold entry ⊣⊢ call_spec original runtime hold entry.
  Proof.
    intros Hold Hnew. iSplit; iIntros "H".
    - by iApply (checked_call_spec Hold with "H").
    - by iApply (refine_call_spec _ _ _ _ _ (checked_complete _ _ _ _ Hnew) with "H").
  Qed.
End Dispatch.
