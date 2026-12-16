From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheProfile
  CacheBuilder CachePair.
From SnakeEyes.Iris Require Import Ownership CountedTransition RegisteredReply CacheInsert
  CachePair.
From SnakeEyes.CAPI Require Import Binary Reference AsciiConversion ImportCache AddThenGet.
From SnakeEyes.Examples.ImportCache Require Import Code Proof.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable b : builder S Id.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client make invoke drop : loc.
  Local Notation add := (insertion b).
  Local Notation read := (profile (callbacks b)).
  Local Notation calls := (services add read runtime receiver owned client make invoke drop).

  Definition response rs out next v :=
    (optional_ref owned (issued id out) v ∗
      runtime (next,register rs (issued id out)) (pending out))%I.

  Lemma wp_reply arg ptr input key s rs out next :
    initializes b -> decodes b -> run_both b input key s = (out,next) ->
    calls -∗ name arg input -∗ receiver ptr key -∗ runtime (s,rs) None -∗
    WP call_pair client arg.1 ptr {{ v,
      name arg input ∗ receiver ptr key ∗ response rs out next v }}.
  Proof.
    iIntros (Hinit Hdecode Hanswer) "(Hfn & Ha & Hg & Hd & Htest) Hname Hkey Hw".
    iPoseProof (wp_add_then_get add read runtime receiver owned client make invoke drop
      arg ptr input key (s,rs) with "Hfn Ha Hg Hd Htest Hname Hkey Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r last Hrun) "[Hr Hw]".
    apply (both_ok b input key Hinit Hdecode s rs) in Hrun.
    rewrite Hanswer in Hrun. destruct Hrun as [-> ->]. destruct out; by iFrame.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable d : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation graph := (pinned (registered γ pool η) (root γ) d).

  (* Run the graph service with its own occurrence multiset. Both
     executions return the same value, indicator and callback state,
     including all effects of releasing the added module. *)
  Theorem wp_pair_retained arg ptr input key s rs other out next :
    supported b d pool -> run_both b input key s = (out,next) ->
    calls -∗ name arg input -∗ receiver ptr key -∗ runtime (s,rs) None -∗
    root γ key -∗ graph (s,other) None -∗
    WP call_pair client arg.1 ptr {{ v,
      name arg input ∗ receiver ptr key ∗ response rs out next v ∗
      root γ key ∗ delivered d pool γ η other out next }}.
  Proof.
    iIntros (Hok Hanswer) "Hclient Hname Hkey Hw Hroot Hgraph".
    iMod (execute b d pool γ η input key s other out next Hok Hanswer with "Hroot Hgraph")
      as "[Hroot Hout]".
    destruct Hok as [[(_ & _ & _ & Hinit & _) [_ Hdecode]] _].
    iPoseProof (wp_reply _ _ _ _ _ _ _ _ Hinit Hdecode Hanswer
      with "Hclient Hname Hkey Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)". by iFrame.
  Qed.

  (* Close only the graph result. A miss or error needs no release.
     A hit closes one occurrence even if it aliases an input. *)
  Theorem wp_pair_closed arg ptr input key s rs other out next :
    supported b d pool -> run_both b input key s = (out,next) ->
    calls -∗ name arg input -∗ receiver ptr key -∗ runtime (s,rs) None -∗
    root γ key -∗ graph (s,other) None -∗
    WP call_pair client arg.1 ptr {{ v,
      name arg input ∗ receiver ptr key ∗ response rs out next v ∗
      root γ key ∗ graph (close b out next,other) (pending out) }}.
  Proof.
    iIntros (Hok Hanswer) "Hclient Hname Hkey Hw Hroot Hgraph".
    iPoseProof (wp_pair_retained _ _ _ _ _ _ _ _ _ Hok Hanswer
      with "Hclient Hname Hkey Hw Hroot Hgraph") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & Hout)".
    iMod (release_result b d pool γ η other out next with "Hout") as "$". done.
  Qed.
End Agreement.
