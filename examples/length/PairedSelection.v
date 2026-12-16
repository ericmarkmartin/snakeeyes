From SnakeEyes.Runtime Require Import Result Effects Truth Length.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Decision ReturnObject TruthTest Select SelectReport.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Truth Reference.
From SnakeEyes.Examples.Length Require Import Code Proof.

Definition second_when_true how := match how with AndThen => true | OrElse => false end.

Section Calls.
  Context `{!refinedcG Σ} {Id : Type}.
  Variable how : connect.
  Variable p q : loc.

  Definition select_entry client test promote :=
    fntbl_entry client (operand_body (second_when_true how) test promote).

  Definition selected_pointer (r : api_result bool Id) :=
    match r with Returned b => selected_identity how p q b | Raised _ => NULL_loc end.

  Definition promote_branch promote (Φ : val -> iProp Σ) (r : api_result bool Id) :=
    match r with
    | Returned b => WP call_ptr promote (selected_identity how p q b) {{ Φ }}
    | Raised _ => Φ (val_of_loc NULL_loc)
    end%I.

  Lemma wp_operands client test promote (Φ : val -> iProp Σ) :
    select_entry client test promote -∗
    run (truth_binding IsTrue test) p (promote_branch promote Φ) -∗
    WP call_pair client p q {{ Φ }}.
  Proof.
    iIntros "Hclient Htest". iApply (wp_client_operand with "Hclient").
    iApply (wp_wand with "Htest"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "H". destruct r as [b|e].
    - iExists (bool_to_Z b). iSplit; first by destruct b.
      iRight. iExists b. iSplit; first done.
      iEval (rewrite /promote_branch) in "H". by destruct how, b.
    - iExists (-1). iSplit; first done. iLeft. by iFrame.
  Qed.
End Calls.

(* The caller keeps both borrowed handles. Its one new reference
   and the pending exception are mutually exclusive. Neither branch
   asks for the second operand's truth value. *)
Section Pair.
  Context `{!refinedcG Σ}.
  Context {W Id Slot Method F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable lookup : W -> Id -> option Method * option Method.
  Variable test : Method -> runtime_action W Id bool.
  Variable count : Method -> runtime_action W Id (length_value (max_int ssize_t)).
  Variable runtime : W -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable how : connect.
  Variable p q : loc.
  Variable x y : Id.
  Variable w : W.
  Local Notation ask := (ask_truth lookup test count).
  Local Notation result := (operand_result how x y).
  Local Notation arg p x := (live_argument receiver p (Some x)).
  Local Notation trace r after := (selected_run m ask [y;x] (short_circuit how tt)
    w (select_steps r) (result r) after).

  Definition selection_reply r after v :=
    (⌜val_to_loc v = Some (selected_pointer how p q r)⌝ ∗ arg p x ∗ arg q y ∗
      new_ref_result runtime owned (result r) after v)%I.

  Lemma promote_selected promote r after :
    newref_spec runtime receiver owned promote -∗ arg p x -∗ arg q y -∗
    runtime after (pending r) -∗ promote_branch how p q promote (selection_reply r after) r.
  Proof.
    iIntros "#Hpromote Hp Hq Hw". destruct r as [b|e].
    - rewrite /selection_reply /promote_branch. destruct how, b;
        first [iPoseProof ("Hpromote" with "Hp Hw") as "H";
                 iApply (wp_wand with "H"); iIntros (v) "(%Hv & Hp & Howned & Hw)"
              |iPoseProof ("Hpromote" with "Hq Hw") as "H";
                 iApply (wp_wand with "H"); iIntros (v) "(%Hv & Hq & Howned & Hw)"];
        rewrite /new_ref_result /=; by iFrame.
    - rewrite /promote_branch /selection_reply /new_ref_result /=.
      iFrame. by rewrite val_to_of_loc.
  Qed.

  Definition paired_selection v :=
    (∃ r after, ⌜ask tt x w r after ∧ trace r after⌝ ∗ selection_reply r after v)%I.

  Theorem wp_paired_selection client truth promote :
    select_entry how client truth promote -∗
    truth_spec lookup test count runtime receiver IsTrue truth -∗
    newref_spec runtime receiver owned promote -∗ arg p x -∗ arg q y -∗ runtime w None -∗
    WP call_pair client p q {{ paired_selection }}.
  Proof.
    iIntros "Hclient Htruth Hpromote [%Hp Hp] Hq Hw".
    iEval (rewrite truth_spec_equiv) in "Htruth".
    iApply (wp_operands (Id := Id) with "Hclient").
    iApply (run_wand _ with "(Htruth Hp Hw)"). iIntros (r) "H".
    iDestruct "H" as (after Hcall) "[Hp Hw]".
    have Htrace : trace r after by apply short_circuit_exact; exists r.
    iPoseProof (promote_selected promote r after with "Hpromote [$Hp] Hq Hw") as "H"; first done.
    destruct r as [b|e].
    - iApply (wp_wand with "H"). iIntros (v) "H". iExists (Returned b), after. by iFrame.
    - iExists (Raised e), after. by iFrame.
  Qed.
End Pair.
