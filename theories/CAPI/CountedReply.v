From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram.
From SnakeEyes.Iris Require Import Ownership RegisteredReply RegisteredResult.
From SnakeEyes.CAPI Require Import Reference HandleTable HandleDrop.

(* A graph occurrence and permission to test a physical pointer are
   separate resources. A raised result hands neither to the caller. *)
Section Reply.
  Context {S : Type}
    `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable tab : table Id.
  Local Notation current := (registered γ pool η).
  Local Notation plain := (at_pointer tab (root γ)).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation state t rs out := ((t,register rs (issued Some out)) : world S Id).

  Lemma plain_reply rs out t v :
    new_ref_result current plain out (state t rs out) v ⊣⊢
    ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗ returned γ pool η rs out t.
  Proof. by rewrite returned_pointer. Qed.

  Definition tested (out : api_result Id Id) (v : val) : iProp Σ :=
    (⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
      match out with
      | Returned x => wp_if_precond (address tab x)
      | Raised _ => emp
      end)%I.

  Lemma tested_reply rs out t v :
    new_ref_result current owned out (state t rs out) v ⊣⊢
    tested out v ∗ returned γ pool η rs out t.
  Proof.
    rewrite returned_pointer /tested. destruct out as [x|e].
    - iSplit.
      + iIntros "(Hv & [Hx Hptr] & Hw)". by iFrame.
      + iIntros "([Hv Hptr] & Hx & Hw)". by iFrame.
    - rewrite right_id. done.
  Qed.
End Reply.
