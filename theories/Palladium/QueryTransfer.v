From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Binding Resources ActionUpdate.

(* Prove a query by selecting another operation on the same receiver.
   Selection may use the full pre-state. Result conversion must account
   for the pending exception at every successor of the chosen call. *)
Section Transfer.
  Context {W A B : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable source : runtime_action W Id A.
  Variable target : runtime_action W Id B.
  Variable Γ : environment Σ W Id.
  Variable x : Id.
  Variable K : W -> api_result A Id -> iProp Σ.
  Variable L : W -> api_result B Id -> iProp Σ.
  Variable convert : api_result A Id -> api_result B Id.
  Local Notation core := (graph_runtime heap γ id extra).

  Lemma transfer_query_update (P : W -> Prop) :
    (∀ w, core w None -∗ evidence Γ w -∗ ⌜P w⌝) ->
    (∀ w out after, P w -> (target x w out after <->
      ∃ r, source x w r after ∧ out = convert r)) ->
    (∀ w r, core w (pending_error r) -∗ K w r ==∗
      core w (pending_error (convert r)) ∗ L w (convert r)) ->
    (∀ δ, operation_typed γ δ heap extra source Γ x K) ->
    (∀ δ, operation_typed γ δ heap extra target Γ x L).
  Proof.
    rewrite !operation_update. iIntros (Hpre Hedges Hpost Hsource w) "Hx Hw Henv".
    iAssert ⌜P w⌝%I as %Hp.
    { by iApply (Hpre w with "Hw Henv"). }
    iDestruct (Hsource w with "Hx Hw Henv") as "[%Hen Hsteps]". iSplit.
    { iPureIntro. destruct Hen as (r & after & Hr). exists (convert r), after.
      apply (Hedges _ _ _ Hp). by exists r. }
    iIntros (out after Ha). apply (Hedges _ _ _ Hp) in Ha as (r & Hr & ->).
    iMod ("Hsteps" $! r after with "[]") as "(Hx & Hw & HK)"; first done.
    iFrame. by iApply (Hpost with "Hw HK").
  Qed.

  Lemma transfer_query (P : W -> Prop) :
    (∀ w, core w None -∗ evidence Γ w -∗ ⌜P w⌝) ->
    (∀ w out after, P w -> (target x w out after <->
      ∃ r, source x w r after ∧ out = convert r)) ->
    (∀ r, pending_error (convert r) = pending_error r) ->
    (∀ w r, K w r -∗ L w (convert r)) ->
    (∀ δ, operation_typed γ δ heap extra source Γ x K) ->
    (∀ δ, operation_typed γ δ heap extra target Γ x L).
  Proof.
    intros Hpre Hedges Hpending Hpost. eapply transfer_query_update; try eassumption.
    iIntros (w r) "Hw HK". rewrite Hpending. iModIntro. iFrame. by iApply Hpost.
  Qed.
End Transfer.
