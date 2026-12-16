From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects CacheProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Ownership Loan
  GraphTransition CountedTransition RegisteredReply Realization.

Section Replies.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {S : Type} `{!ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation state := (counted γ pool η).
  Local Notation issued item := (λ x, accepted_ref hold (item x)).

  (* Retains can change the ledger without changing any observable
     callback state. Each occurrence still carries a linear token. *)
  Definition private_roots s err := (∃ rs, state s rs err)%I.

  Lemma private_answer {A B} item (read : A -> S -> api_result B Id * S) a s :
    available pool (target item (read a s).1) ->
    private_roots s None -∗
    run_effect private_roots (answer γ pool η item read) a (related (read a)) s
      (λ out _, success_refs (issued item) out).
  Proof.
    iIntros (Hsafe) "H". iDestruct "H" as (rs) "Hw".
    iPoseProof (run_answer γ pool η item read (λ _,None) a (s,rs) Hsafe with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (after Hreply) "[Hr Hw]".
    apply (observe_at item read (λ _,None) a (s,rs)) in Hreply as [-> ->].
    iExists (read a s).2. iSplit; first done. iFrame "Hr". iExists _. iExact "Hw".
  Qed.

  Lemma implement_private {A B} borrow item (read : A -> S -> api_result B Id * S) :
    ready pool item read -> ⊢ loan_operation private_roots borrow (issued item)
      (λ a, related (read a)) (answer γ pool η item read).
  Proof.
    intros Hready. iIntros "!>" (a s) "Ha Hw".
    iApply (run_effect_frame with "Ha").
    iApply (private_answer _ _ a s (Hready _ _) with "Hw").
  Qed.

  (* This service models the reference increment implicit in returning
     a borrowed input as a fresh owned result. The input's root supplies
     the required evidence of liveness. *)
  Definition copy := answer γ pool η Some (λ x s, (Returned x,s)).

  Lemma implement_copy : ⊢ loan_operation private_roots hold hold succeed copy.
  Proof.
    iIntros "!>" (x s) "Hx Hw".
    iAssert (⌜live pool x⌝)%I as %Hx.
    { iDestruct "Hw" as (rs) "[Hs _]". iApply (root_live with "Hs Hx"). }
    iApply (run_effect_frame with "Hx").
    iApply (private_answer Some (λ obj state, (Returned obj,state)) x s Hx with "Hw").
  Qed.

  Lemma realize_copy : realizable copy.
  Proof. apply realize_answer. Qed.
End Replies.
