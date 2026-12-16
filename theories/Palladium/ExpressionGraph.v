From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap.
From SnakeEyes.Palladium Require Import Expression ExpressionOwnership.

(* An exclusive logical graph is one possible implementation of
   primitive operations. Keep its record facts, private roots and
   any additional interpreter invariant behind the frame boundary. *)
Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable heap : W -> object_heap Id.
  Variable reserve : gmultiset Id.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Implicit Types (γ : object_names) (held : list Id) (w : W) (err : option Id).

  Definition tracing_policy γ : root_policy Σ W Id :=
    λ w err outside, (⌜outside = reserve⌝ ∗ group_facts γ (records (heap w)) ∗
      ([∗ mset] x ∈ reserve, root γ x) ∗ extra γ w err)%I.

  Lemma roots_from_multiset γ held :
    ([∗ mset] x ∈ list_to_set_disj held, root γ x) ⊣⊢ list_roots γ held.
  Proof.
    induction held as [|x held IH].
    - by rewrite list_to_set_disj_nil big_sepMS_empty /list_roots big_sepL_nil.
    - by rewrite list_to_set_disj_cons big_sepMS_disj_union big_sepMS_singleton IH list_roots_cons.
  Qed.

  Lemma tracing_frame γ held w err :
    protected_frame γ heap (tracing_policy γ) held w err ⊣⊢
      tracing_state γ (heap w) (reserve ⊎ list_to_set_disj held) ∗ extra γ w err ∗
      ([∗ mset] x ∈ reserve, root γ x) ∗ list_roots γ held.
  Proof.
    rewrite /protected_frame /tracing_policy /tracing_state.
    iSplit.
    - iIntros "[H Hrefs]". iDestruct "H" as (outside) "(Hs & -> & Hfacts & Hp & He)".
      by iFrame.
    - iIntros "([Hs Hfacts] & He & Hp & Hrefs)". iFrame "Hrefs". iExists reserve. by iFrame.
  Qed.

  Lemma tracing_start held w :
    heap_closed (heap w) ->
    rooted (heap w) (reserve ⊎ list_to_set_disj held) ->
    (∀ γ, prior_retirements γ (heap w) ==∗ extra γ w None) -∗
    |==> ∃ γ, protected_frame γ heap (tracing_policy γ) held w None.
  Proof.
    iIntros (Hclosed Hrooted) "Hinit".
    iMod (bootstrap_graph _ _ Hclosed Hrooted) as (γ) "(Hs & Hdead & Hroots)".
    iMod ("Hinit" with "Hdead") as "Hextra".
    iModIntro. iExists γ. rewrite tracing_frame.
    iEval (rewrite big_sepMS_disj_union roots_from_multiset) in "Hroots". by iFrame.
  Qed.

  (* One root is exported both on successful object-valued calls
     and on exceptions. The operation itself chooses which graph
     changes are permitted, including retirement and reentrancy. *)
  Lemma supports_traced γ held w action out after x :
    effect_at action w out after -> result_roots out = [x] ->
    (let rs := reserve ⊎ list_to_set_disj held in
     tracing_state γ (heap w) rs -∗ extra γ w None ==∗
       tracing_state γ (heap after) (rs ⊎ {[+ x +]}) ∗
       root γ x ∗ extra γ after (pending out)) -∗
    supports_expression γ heap (tracing_policy γ) held w action.
  Proof.
    iIntros (Hexact Hout) "Hcall".
    iApply (supports_exact _ _ _ _ _ _ _ _ Hexact).
    rewrite !tracing_frame Hout. replace ([x] ++ held) with (x :: held) by done.
    rewrite list_roots_cons list_to_set_disj_cons.
    iIntros "(Hs & He & Hp & Hrefs)".
    iMod ("Hcall" with "Hs He") as "(Hs & Hx & He)".
    iModIntro. rewrite (comm_L _ {[+ x +]}) assoc_L. by iFrame.
  Qed.
End Graph.
