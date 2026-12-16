From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ParseArgs ArgumentSlots Objects
  KeywordCode KeywordFlow KeywordRun KeywordEdit KeywordHeap.
From SnakeEyes.Iris Require Import Contract Realization Ownership Tracing GraphBootstrap
  CursorState ArgumentSlots KeywordCode KeywordFlow KeywordRun KeywordHeap.

Local Notation word := (λ saved : scene * nat, Some saved.2).
Local Notation positional := (λ x, x = first).

Section Interpreter.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * phase), !ghost_varG Σ (cursor_cell nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation free := (runtime γ η).
  Local Notation loan := (held γ η).

  Lemma comparison_valid : correct compare_key.
  Proof. intros key w. split; [apply compare_change|apply compare_live]. Qed.

  Lemma fetch_update key w :
    let answer := compare_key key w in
    free w None ==∗ acquired free loan answer.2 answer.1.
  Proof. exact (KeywordGraph.fetch_update γ η _ _ key w (immediate_valid γ) comparison_valid). Qed.

  Lemma services_ready : updates model free handle word loan positional.
  Proof. exact (KeywordGraph.services_ready γ η _ _ (immediate_valid γ) comparison_valid). Qed.

  Definition interpreter := implementation model free handle word loan positional.
  Lemma interpreter_real mode : realizable (interpret interpreter (task mode)).
  Proof. apply realize_interpret, machine_available, services_ready. Qed.

  (* Outputs are raw words. Neither preserved caller roots nor new
     owned results are hidden behind an existential multiset. *)
  Theorem run_scenario mode ps old :
    length ps = length (labels mode) ->
    free (initial mode) None -∗ cells handle ps old -∗
    run (interpret interpreter (task mode)) ps (λ answer,
      ⌜answer = status (response mode)⌝ ∗
      free (finished mode) (pending_error (status (response mode))) ∗
      cells handle ps (patch Some old (writes (response mode))))%I.
  Proof.
    intros Hlen. iIntros "Hw Hp".
    iPoseProof (run_exact model free handle word loan positional _ (initial mode) ps old
      (inputs mode) with "Hw Hp") as "H"; first by rewrite Hlen; apply input_space.
    destruct (computed mode) as [Hreply Hafter]. rewrite -Hreply -Hafter -patch_erased.
    by iApply "H".
  Qed.

  Theorem realized mode p q r a b c :
    mode <> Alias ->
    free (initial mode) None -∗ handle p a -∗ handle q b -∗ handle r c ==∗
    free (finished mode) (pending_error (status (response mode))) ∗
    handle p (Some first) ∗ handle q (Some early) ∗
    handle r (match mode with Remove | Extra => Some late | _ => c end).
  Proof.
    iIntros (Hthree) "Hw Hp Hq Hr".
    iPoseProof (run_scenario mode [p;q;r] [a;b;c] with "Hw [Hp Hq Hr]") as "H";
      [by destruct mode|by iFrame|].
    iMod (interpreter_real mode _ _ with "H") as (answer) "(_ & $ & H)".
    by destruct mode; iDestruct "H" as "($ & $ & $ & _)".
  Qed.
End Interpreter.

Section Examples.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * phase), !ghost_varG Σ (cursor_cell nat)}.

  (* A later comparison retires the earlier value in the actual graph.
     The output word remains available on success and on failure. *)
  Theorem retired_during_parse mode :
    mode = Remove \/ mode = Throw ->
    ⊢ |==> ∃ γ η p q r,
      runtime γ η (finished mode) (pending_error (status (response mode))) ∗
      ([∗ mset] x ∈ reserved, root γ x) ∗
      handle p (Some first) ∗ handle q (Some early) ∗
      handle r (match mode with Remove => Some late | _ => None end) ∗
      retired γ early ∗ ⌜~live (heap (finished mode)) early⌝.
  Proof.
    iIntros (Hmode). iMod (bootstrap_graph _ _ (closed (initial mode)) (rooted_at (initial mode)))
      as (γ) "(Hs & _ & Hroots)".
    iMod (ghost_var_alloc (initial mode,Pending None)) as (η) "Hv".
    iMod (new_cell (inr (None : option nat))) as (p) "Hp".
    iMod (new_cell (inr (None : option nat))) as (q) "Hq".
    iMod (new_cell (inr (None : option nat))) as (r) "Hr".
    iMod (realized γ η mode p q r None None None with "[Hs Hv] Hp Hq Hr") as "(Hw & Hp & Hq & Hr)";
      [by destruct Hmode as [-> | ->] | by destruct mode; iFrame |].
    iModIntro. iExists γ,η,p,q,r. iFrame "Hp Hq Hroots".
    iAssert (retired γ early) as "#Hd".
    { iDestruct "Hw" as "(_ & _ & _ & Hd)". by destruct Hmode as [-> | ->]. }
    iFrame "Hw Hd". destruct Hmode as [-> | ->]; iFrame; iPureIntro; by apply gone_dead.
  Qed.
End Examples.
