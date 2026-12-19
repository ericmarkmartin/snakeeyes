From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ContextEdge CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase GraphHandles
  Collection Tracing CountedGraph CountedTransition RegisteredRoots RegisteredAlias
  RegisteredReply RootRelease ContextEdge RegisteredContext.

Section Sweep.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation held := (accepted_ref (root γ)).
  Local Notation first rs err item := (with_indicator (register rs item) err).

  (* Keep the optional reference across one sweep. The ordinary ledger
     excludes this occurrence but includes any other aliases. *)
  Definition retained h (s : S) rs err item :=
    (⌜heap_closed h ∧ rooted h (first rs err item)⌝ ∗ held item ∗
      observed γ η h (register rs item) err s)%I.

  Lemma collect h (s : S) rs err item :
    held item -∗ group_facts γ (records h) -∗
    counted γ h η s (register rs item) err ==∗ retained h s rs err item.
  Proof.
    iIntros "Hx Hfacts Hw".
    iAssert (⌜heap_closed h ∧ rooted h (first rs err item)⌝)%I as %Hvalid.
    { iDestruct "Hw" as "[Hs _]". by iApply (trace_valid with "Hs"). }
    iMod (RootRelease.collect γ η h _ _ s with "Hfacts Hw") as "H".
    iModIntro. by iFrame.
  Qed.

  Lemma release h (s : S) rs err item :
    let mid := sweep h (first rs err item) in
    retained h s rs err item ==∗ observed γ η h rs err s ∗
      retired_facts γ (candidates mid (with_indicator rs err)).
  Proof.
    iIntros (mid) "([%Hclosed %Hroots] & Hx & Hfacts & Hw & Hold)".
    have Hsub : ∀ x,x ∈ with_indicator rs err -> x ∈ first rs err item.
    { intros x. rewrite register_indicator. destruct item; simpl; multiset_solver. }
    iMod (RegisteredAlias.release γ mid η s rs err item with "Hw Hx") as "Hw".
    by iApply (collect_again γ η h _ _ _ s Hclosed Hroots Hsub with "Hold Hfacts Hw").
  Qed.

  Variable site : context_site Id.
  Variable get : S -> option Id.
  Local Notation src := (owner site).

  (* Read a strong result, then release the caller's receiver reference.
     Neither this release nor the final release above runs Python code.
     Alias and cycle cases need no identity side conditions. *)
  Theorem read_and_release s rs err :
    root γ src -∗ remainder γ site -∗
    storage γ η site get s (register rs (Some src)) err ==∗
    retained (heap site (get s)) s rs err (get s).
  Proof.
    iIntros "Hr Hrest Hw".
    iPoseProof (run_getter γ η site get s _ err with "Hw") as "H".
    iMod (realize_getter γ η site get src _ with "H") as (v) "(-> & Hx & [Hw Hd])".
    have Hswap : register (register rs (Some src)) (get s) =
        register (register rs (get s)) (Some src).
    { destruct (get s); simpl; multiset_solver. }
    iEval (rewrite Hswap) in "Hw".
    iMod (RegisteredAlias.release γ _ η s _ err (Some src) with "Hw Hr") as "Hw".
    iApply (collect with "Hx [Hd Hrest] Hw"). rewrite ContextEdge.focus. by iFrame.
  Qed.
End Sweep.
