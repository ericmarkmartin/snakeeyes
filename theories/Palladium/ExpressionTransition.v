From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Ownership Size Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionInterop.

(* A useful small class of abstract callees changes runtime state
   outside the object graph. It returns or raises a live object and
   can alias any of the operands. A graph update needs its own proof. *)
Definition exit_identity {Id} (out : api_result Id Id) :=
  match out with Returned x => x | Raised e => e end.

Section Transition.
  Context {W Frame Native : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable k : destination Frame Native.
  Variable δ : gname.
  Local Notation hold := (root γ).
  Local Notation runtime := (physical δ (graph_runtime heap γ id (λ _ _, emp%I))).

  Lemma graph_preserving_body :
    (∀ f xs w, resolve m f xs w = k -> ∃ out after, enter m k f xs w out after) ->
    (∀ f xs w out after, resolve m f xs w = k -> enter m k f xs w out after ->
      heap after = heap w ∧ live (heap w) (exit_identity out)) ->
    ⊢ body_spec m runtime hold k (call_entry m δ).
  Proof.
    iIntros (Htotal Hvalid). iIntros "!>" (f xs w Hsel) "Hf Hxs [Ht [Hstate _]]".
    iExists w. iFrame "Ht". iSplit.
    - iPureIntro. rewrite (call_selected _ _ _ _ _ Hsel). by apply Htotal.
    - iIntros (out after Hcall) "Ht". rewrite (call_selected _ _ _ _ _ Hsel) in Hcall.
      destruct (Hvalid _ _ _ _ _ Hsel Hcall) as [Hsame Hlive].
      iDestruct "Hstate" as (rs) "[Hs _]".
      iMod (root_acquire _ _ _ _ Hlive with "Hs") as "[Hs Hr]".
      iModIntro. iExists after. iSplit; first done. iFrame "Hf Hxs Ht".
      destruct out as [x|e].
      + iFrame "Hr". iSplitL; last done. iExists _. rewrite Hsame. by iFrame.
      + iSplitR; first done. iSplitL; last done. iExists _. rewrite Hsame. by iFrame.
  Qed.
End Transition.
