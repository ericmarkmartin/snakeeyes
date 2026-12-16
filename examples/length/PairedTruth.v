From SnakeEyes.Runtime Require Import Result Effects Length Truth.
From SnakeEyes.Palladium Require Import Language Decision DecisionTrace TruthTest TruthRun.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Truth.
From SnakeEyes.Examples.Truth Require Import Code.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch Truth.

(* The C contract and the finite truth program share the entire
   operation, including the selected world after an exceptional
   callback. The two machines keep their own WP and value encoding. *)
Section Pair.
  Context `{!refinedcG Σ}.
  Context {W Id Slot Method F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable lookup : W -> Id -> option Method * option Method.
  Variable test : Method -> runtime_action W Id bool.
  Variable count : Method -> runtime_action W Id (length_value (max_int ssize_t)).
  Variable runtime : W -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation ask := (ask_truth lookup test count).
  Local Notation steps := (decision_run m ask).

  Definition paired_truth op p x w v : iProp Σ :=
    (∃ r after,
      ⌜steps (enter [x] [] (truth_program op 0)) (w,None) (truth_steps r)
        (truth_value op r) (after,pending r)⌝ ∗
      ⌜val_to_Z v i32 = Some (encode_result (truth_int op) (-1) r).1⌝ ∗
      receiver p x ∗ runtime after (pending r))%I.

  Lemma truth_post_pair op p x w v :
    truth_post lookup test count runtime receiver op p x w v ⊣⊢ paired_truth op p x w v.
  Proof.
    rewrite /truth_post /paired_truth. iSplit; iDestruct 1 as (r after Ha) "H";
      iExists r, after; iSplit.
    - iPureIntro. by apply (truth_run_exact m ask op [x] [] 0 x w eq_refl).
    - by destruct r.
    - iPureIntro. by apply (truth_run_exact m ask op [x] [] 0 x w eq_refl).
    - by destruct r.
  Qed.

  Variable bool_code : Method -> (bool + addr)%type.
  Variable len_code : Method -> addr.

  Definition truth_client_entry op client entry : iProp Σ :=
    fntbl_entry client (match op with
      | IsTrue => impl_client_truth entry
      | LogicalNot => impl_client_not entry
      end).

  Theorem wp_paired_truth env op api entry client p x w :
    truth_heap lookup bool_code len_code runtime receiver env -∗
    truth_handlers lookup bool_code len_code test count runtime receiver -∗
    fntbl_entry api (truth_body env) -∗ fntbl_entry (type_api env) impl_Py_TYPE -∗
    truth_export op api entry -∗ truth_client_entry op client entry -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ paired_truth op p x w }}.
  Proof.
    iIntros "Hheap Hhandlers Hapi Htype Hentry Hclient Hp Hw".
    iPoseProof (wp_linked_truth lookup bool_code len_code test count runtime receiver
      env op api entry client with "Hheap Hhandlers Hapi Htype Hentry Hclient") as "#Hlinked".
    iApply (wp_wand with "(Hlinked Hp Hw)"). iIntros (v) "H".
    by rewrite -truth_post_pair.
  Qed.
End Pair.
