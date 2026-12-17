From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Loan GraphTransition
  RegisteredReply.

Section Borrowed.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable read : A -> S -> api_result Id Id * S.
  Local Notation current := (registered γ pool η).
  Local Notation no := (λ _,None).

  (* Presence in a fixed reservation pool carries no root and grants
     no permission to access storage. A returned borrowed object and a
     raised exception must both have live labels, but only the latter
     changes the indicator. *)
  Definition reserved x := (⌜live pool x⌝ : iProp Σ)%I.

  Lemma implement input :
    ready pool Some read ->
    ⊢ loan_operation current input reserved (observe no read no)
      (answer γ pool η no read).
  Proof.
    intros Hsafe.
    have Hnone : ready pool no read.
    { intros a s. specialize (Hsafe a s). by destruct (read a s).1. }
    iPoseProof (implement_reply γ pool η no read input Hnone) as "#H".
    iIntros "!>" (a [s rs]) "Ha Hw".
    iApply (run_effect_wand with "(H Ha Hw)"). iIntros (out t Ho) "[$ _]".
    apply (observe_at no read no a (s,rs)) in Ho as [-> _].
    specialize (Hsafe a s). rewrite /reply /=. destruct (read a s).1; [by iPureIntro|done].
  Qed.
End Borrowed.
