From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram Compilation
  CompilerScene CompilerTrace.
From SnakeEyes.Iris Require Import Ownership RegisteredStart CompilerExample.
From SnakeEyes.CAPI Require Import Compilation AsciiConversion CStringShares Reference.
From SnakeEyes.Examples.Compilation Require Import Modes.
Require SnakeEyes.Runtime.CacheScene.

Definition selector k : Z :=
  match request k with
  | Some Interactive => 256
  | Some ModuleInput => 257
  | Some Expression => 258
  | Some Signature => 345
  | None => -1
  end.
Definition flag k := i2v (selector k) i32.

Lemma decode_flag k : mode (flag k) (request k).
Proof. exists (selector k). by destruct k; vm_compute. Qed.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable runtime : world scene nat -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation callbacks := CompilerScene.services.
  Local Notation services := (Modes.services callbacks runtime owned client api).
  Local Notation reply := (Modes.reply runtime owned).
  Local Notation pool := CacheScene.pool.

  (* The C client receives its result. An independent interpretation
     of the same stages closes the result in the graph. *)
  Theorem wp_case k p q rs :
    services -∗ name p (raw k) -∗ name q (file_bytes k) -∗ runtime (begin k,rs) None -∗
    WP call_compile client (p,q,flag k) {{ v,name p (raw k) ∗ name q (file_bytes k) ∗
      reply rs (outcome k) (final k) v ∗ finished k }}.
  Proof.
    iIntros "Hcall Hp Hq Hw".
    iMod (start_empty pool (begin k) CacheScene.closed_pool) as (γ η) "[Hfacts Hg]".
    iPoseProof (wp_graph_closed callbacks runtime owned client api pool γ η (flag k)
      (request k) p q (arguments k) (begin k) rs ∅ (outcome k) (final k)
      (decode_flag k) CompilerExample.safe (recorded k) with "Hcall Hp Hq Hw Hg") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & Hg)".
    iEval (rewrite CompilerExample.balance) in "Hg". iExists γ,η. by iFrame.
  Qed.

  Corollary wp_failed k e p q rs :
    outcome k = Raised e ->
    services -∗ name p (raw k) -∗ name q (file_bytes k) -∗ runtime (begin k,rs) None -∗
    WP call_compile client (p,q,flag k) {{ v,name p (raw k) ∗ name q (file_bytes k) ∗
      optional_ref owned None v ∗ runtime (final k,rs) (Some e) ∗ finished k }}.
  Proof.
    iIntros (Herr) "Hcall Hp Hq Hw".
    iPoseProof (wp_case k p q rs with "Hcall Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & Hr & $)".
    iEval (rewrite Herr) in "Hr". done.
  Qed.

  Corollary wp_shared x f rs :
    services -∗ name (x,f) (raw Alias) -∗ runtime (begin Alias,rs) None -∗
    WP call_compile client ((x,f),(x,f),flag Alias) {{ v,
      name (x,f) (raw Alias) ∗ optional_ref owned (Some code_id) v ∗
      runtime (final Alias,rs ⊎ {[+ code_id +]}) None ∗ finished Alias }}.
  Proof.
    iIntros "Hcall Hname Hw".
    iDestruct (name_shares with "Hname") as "[Hs Hn]".
    iPoseProof (wp_case Alias (x,(f/2)%Qp) (x,(f/2)%Qp) rs with "Hcall Hs Hn Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hs & Hn & [$ $] & $)".
    by iApply (join_name with "Hs Hn").
  Qed.
End Cases.
