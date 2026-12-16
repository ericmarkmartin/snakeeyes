From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheBuilder CacheBuilderRun.
From SnakeEyes.Iris Require Import Ownership CountedTransition RegisteredReply CacheInsert
  BuilderBytes BuilderExecute.
From SnakeEyes.CAPI Require Import Reference ObjectCall AsciiConversion ImportCache.
From SnakeEyes.Examples.ImportCache Require Import Code Proof.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable b : builder S Id.
  Variable d : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Local Notation graph := (pinned (registered γ pool η) (root γ) d).
  Local Notation m := (insertion b).
  Local Notation service := (fntbl_entry client (impl_client_add_ref api) ∗
    ref_api m runtime owned api)%I.

  Lemma wp_reply arg input s rs out next :
    supported b d pool -> bytes b input s = (out,next) ->
    service -∗ name arg input -∗ runtime (s,rs) None -∗
    WP from_bytes client arg {{ v, name arg input ∗
      new_ref_result runtime owned out (next,register rs (issued Some out)) v }}.
  Proof.
    iIntros (Hok Hanswer) "[Hfn Hapi] Hname Hw".
    iPoseProof (wp_add_ref m runtime owned client api with "Hfn Hapi") as "H".
    iEval (rewrite /ref_api /Iris.ImportCache.ref_spec -object_call_equiv) in "H".
    iApply (wp_wand with "(H Hname Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hrun) "H".
    destruct Hok as [(_ & _ & _ & Hinit & _) [_ Hdecode]].
    apply (bytes_ok b Hinit Hdecode input s rs) in Hrun.
    rewrite Hanswer in Hrun. by destruct Hrun as [-> ->].
  Qed.

  (* Run the generated C entry and a graph implementation in the
     same callback state. They can have different external owners.
     Both obtain a distinct result occurrence on success, and no
     ordinary result occurrence on error. *)
  Theorem wp_built arg input s rs other out next :
    supported b d pool -> bytes b input s = (out,next) ->
    service -∗ name arg input -∗ runtime (s,rs) None -∗ graph (s,other) None -∗
    WP from_bytes client arg {{ v, name arg input ∗
      new_ref_result runtime owned out (next,register rs (issued Some out)) v ∗
      delivered d pool γ η other out next }}.
  Proof.
    iIntros (Hok Hanswer) "Hclient Hname Hw Hg".
    iMod (run_builder b d pool γ η input s other out next Hok Hanswer with "Hg") as "Hout".
    iPoseProof (wp_reply _ _ _ _ _ _ Hok Hanswer with "Hclient Hname Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "[$ $]".
  Qed.

  (* Only the graph run releases its result here. The C caller
     retains its own occurrence in the postcondition. *)
  Theorem wp_graph_closed arg input s rs other out next :
    supported b d pool -> bytes b input s = (out,next) ->
    service -∗ name arg input -∗ runtime (s,rs) None -∗ graph (s,other) None -∗
    WP from_bytes client arg {{ v, name arg input ∗
      new_ref_result runtime owned out (next,register rs (issued Some out)) v ∗
      graph (closing b out next,other) (pending out) }}.
  Proof.
    iIntros (Hok Hanswer) "Hclient Hname Hw Hg".
    iMod (run_closed b d pool γ η input s other out next Hok Hanswer with "Hg") as "Hclosed".
    iPoseProof (wp_reply _ _ _ _ _ _ Hok Hanswer with "Hclient Hname Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "[$ $]".
  Qed.
End Agreement.
