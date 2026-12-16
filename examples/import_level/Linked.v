From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram ImportSurface ImportRunner.
From SnakeEyes.Iris Require Import Ownership CountedTransition RegisteredResult
  ImportResult ImportLedger ImportRunner.
From SnakeEyes.CAPI Require Import Unary Reference DirectImport.
From SnakeEyes.Examples.ImportLevel Require Import Code Proof.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable c : callbacks S Id.
  Variable runtime : S -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Local Notation m := (public c).
  Local Notation take p key := (live_argument receiver p (Some key)).
  Local Notation calls := (fntbl_entry client (impl_client_top api) ∗
    direct_api m runtime receiver owned api)%I.

  (* The call uses just the object entry with three NULL pointers and
     level zero. No general import implementation is assumed. *)
  Theorem wp_reply p key s out next :
    plain_name m key s -> run_import c key s = (out,next) ->
    calls -∗ take p key -∗ runtime s None -∗
    WP call_ptr client p {{ v, take p key ∗ new_ref_result runtime owned out next v }}.
  Proof.
    iIntros (Hname Hnext) "[Hfn Hapi] Hp Hw".
    iApply (wp_top_call with "Hfn").
    iEval (rewrite direct_equiv) in "Hapi".
    iApply (wp_wand with "(Hapi [//] Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (r t Hrun) "H".
    apply (result_ok c key s Hname) in Hrun. rewrite Hnext in Hrun.
    destruct Hrun as [-> ->]. iExact "H".
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation state := (counted γ pool η).
  Local Notation delivered := (returned γ pool η).

  (* The generated C client and an independent logical execution have
     the same value, pending exception and callback state. The logical
     ledger counts the returned occurrence even on an alias of key. *)
  Theorem wp_retained p key s rs out next :
    supported c pool -> plain_name m key s -> run_import c key s = (out,next) ->
    calls -∗ take p key -∗ runtime s None -∗ hold key -∗ state s rs None -∗
    WP call_ptr client p {{ v,
      take p key ∗ new_ref_result runtime owned out next v ∗
      hold key ∗ delivered rs out next }}.
  Proof.
    iIntros (Hok Hname Hnext) "Hcalls Hp Hw Hkey Hgraph".
    iMod (execute c pool γ η key s rs out next Hok Hnext with "Hkey Hgraph") as "[Hkey Hr]".
    iPoseProof (wp_reply _ _ _ _ _ Hname Hnext with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.

  (* The caller can close only the logical result. The C result stays
     owned, while the model includes all effects of the extra release. *)
  Corollary wp_closed p key s rs out next :
    supported c pool -> plain_name m key s -> run_import c key s = (out,next) ->
    calls -∗ take p key -∗ runtime s None -∗ hold key -∗ state s rs None -∗
    WP call_ptr client p {{ v,
      take p key ∗ new_ref_result runtime owned out next v ∗
      hold key ∗ state (close (cache_ops c) out next) rs (pending out) }}.
  Proof.
    iIntros (Hok Hname Hnext) "Hcalls Hp Hw Hkey Hgraph".
    iPoseProof (wp_retained _ _ _ _ _ _ Hok Hname Hnext
      with "Hcalls Hp Hw Hkey Hgraph") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iMod (release_root (cache_ops c) γ pool η rs out next with "H") as "$". done.
  Qed.
End Agreement.
