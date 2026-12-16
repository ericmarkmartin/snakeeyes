From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Truth Indexed SequenceStorage
  GraphCollection GraphCollectionAPI GraphList GraphListEdit GraphSigned SignedScript GraphSize
  GraphTruth AppendLength AppendTruth Condition GuardedAppend.
From SnakeEyes.Iris Require Import GraphListExample GraphSignedExample AppendLengthExample
  ConditionExample.
Require SnakeEyes.Iris.Condition.
From SnakeEyes.CAPI Require Import Unary Binary Size Truth Reference.
Require SnakeEyes.CAPI.Construction.
From SnakeEyes.Examples.Length Require Import Code Proof AppendLength GraphSize Condition.

Local Notation maximum := (max_int ssize_t).
Local Notation enabled flag := (λ (_ : queue_state nat) (_ : nat), flag).
Local Notation sq := (Runtime.AppendLength.callbacks config profile maximum report_seven).
Local Notation mp := (Runtime.AppendLength.mapping config maximum).
Local Notation slots flag :=
  (Runtime.AppendTruth.slots config profile maximum report_seven (enabled flag)).
Local Notation predicate b :=
  (Runtime.GraphTruth.predicate (Runtime.AppendLength.respond config profile b)).
Local Notation counts :=
  (Runtime.GraphTruth.measure config maximum sq SignedScript.available mp).
Local Notation lookup :=
  (Runtime.GraphSize.lookup config maximum sq SignedScript.available ObjectSize).
Local Notation missing := (unavailable config ObjectSize).
Local Notation invoke := (Runtime.GraphSize.invoke config maximum sq mp).

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : queue_state nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation ask flag b :=
    (truth_spec (slots flag) (predicate b) counts runtime receiver IsTrue).
  Local Notation measure := (size_spec lookup missing invoke runtime receiver).
  Local Notation loan := (Construction.loan receiver).
  Local Notation retained := (newref_spec runtime receiver owned).
  Local Notation guard flag b :=
    (wp_guard_at (slots flag) (predicate b) counts runtime receiver lookup missing invoke).

  (* On the second execution there is room for only the first append.
     The size error preserves that append when it propagates. *)
  Lemma wp_twice client truth size p :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    ask true true truth -∗ measure size -∗ receiver p 8%nat -∗ runtime one None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 7⌝ ∗
      WP call_ptr client p {{ u, ⌜val_to_Z u ssize_t = Some (-1)⌝ ∗
        receiver p 8%nat ∗ runtime four (Some 7%nat) }} }}.
  Proof.
    iIntros "#Hfn #Htruth #Hsize Hp Hw".
    iPoseProof (guard true true client truth size p 8%nat one _ three
      (both maximum report_seven) with "Hfn Htruth Hsize Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & Hp & Hw)".
    iApply (guard true true client truth size p 8%nat three _ four
      (second_denied maximum report_seven) with "Hfn Htruth Hsize Hp Hw").
  Qed.

  Lemma wp_inherited client truth size p :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    ask false false truth -∗ measure size -∗ receiver p 8%nat -∗ runtime one None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 7⌝ ∗
      receiver p 8%nat ∗ runtime two None }}.
  Proof.
    iIntros "Hfn Htruth Hsize Hp Hw".
    iApply (guard false false client truth size p 8%nat one _ two
      (storage_test maximum report_seven ltac:(done)) with "Hfn Htruth Hsize Hp Hw").
  Qed.

  (* The two early exits verify without a size service. *)
  Lemma wp_skip client truth size p :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    ask true false truth -∗ receiver p 8%nat -∗ runtime one None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 0⌝ ∗
      receiver p 8%nat ∗ runtime two None }}.
  Proof.
    iIntros "Hfn Htruth Hp Hw".
    iApply (wp_early (slots true) (predicate false) counts runtime receiver
      client truth size p 8%nat one _ two (test_one maximum report_seven false)
      ltac:(discriminate) with "Hfn Htruth Hp Hw").
  Qed.

  Lemma wp_no_space b client truth size p :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    ask true b truth -∗ receiver p 8%nat -∗ runtime four None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      receiver p 8%nat ∗ runtime four (Some 7%nat) }}.
  Proof.
    iIntros "Hfn Htruth Hp Hw".
    iApply (wp_early (slots true) (predicate b) counts runtime receiver
      client truth size p 8%nat four _ four (test_four maximum report_seven b)
      ltac:(discriminate) with "Hfn Htruth Hp Hw").
  Qed.

  Lemma wp_pair how b client truth copy p q :
    fntbl_entry client (operand_body how truth copy) -∗ ask true b truth -∗
    retained copy -∗ loan p 8%nat -∗ loan q 4%nat -∗ runtime one None -∗
    WP call_pair client p q {{ v, ⌜val_to_loc v = Some (pick how p q b)⌝ ∗
      (loan p 8%nat ∗ loan q 4%nat) ∗
      optional_ref owned (Some (pick how 8%nat 4%nat b)) v ∗ runtime two None }}.
  Proof.
    iIntros "Hfn Htruth Hcopy Hp Hq Hw".
    iApply (wp_select_at (slots true) (predicate b) counts runtime receiver owned
      how client truth copy (loan p 8%nat ∗ loan q 4%nat)%I p q 8%nat 4%nat one _ two
      (Iris.Condition.left loan _ _ _ _) (Iris.Condition.right loan _ _ _ _)
      (test_one maximum report_seven b) with "Hfn Htruth Hcopy [Hp Hq] Hw").
    iFrame.
  Qed.

  (* A retained alias remains live across another callback and
     a failed truth test. Only the single loan on p is needed. *)
  Lemma wp_alias_retry how client truth copy length size p :
    fntbl_entry client (operand_body how truth copy) -∗
    fntbl_entry length (impl_client_length size) -∗ ask true true truth -∗
    retained copy -∗ measure size -∗ loan p 8%nat -∗ runtime one None -∗
    WP call_pair client p p {{ v, ⌜val_to_loc v = Some p⌝ ∗
      WP call_ptr length p {{ n, ⌜val_to_Z n ssize_t = Some 7⌝ ∗
        WP call_pair client p p {{ u, ⌜val_to_loc u = Some p⌝ ∗
          WP call_pair client p p {{ err, ⌜err = val_of_loc NULL_loc⌝ ∗
            loan p 8%nat ∗ optional_ref owned (Some 8%nat) v ∗
            optional_ref owned (Some 8%nat) u ∗ runtime four (Some 7%nat) }} }} }} }}.
  Proof.
    iIntros "#Hfn Hlen #Htruth #Hcopy Hsize Hp Hw".
    iPoseProof (wp_alias (slots true) (predicate true) counts runtime receiver owned
      how client truth copy p 8%nat one true two (test_one maximum report_seven true)
      with "Hfn Htruth Hcopy Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [%Hnz Hp] & Hfirst & Hw)".
    iPoseProof (GraphSize.wp_selected config runtime receiver sq SignedScript.available mp
      ObjectSize false length size p 8%nat two _ three (next_size maximum report_seven)
      with "Hlen Hsize Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (n) "($ & Hp & Hw)".
    iPoseProof (wp_alias (slots true) (predicate true) counts runtime receiver owned
      how client truth copy p 8%nat three true four (test_three maximum report_seven true)
      with "Hfn Htruth Hcopy [Hp] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (u) "($ & [_ Hp] & Hsecond & Hw)".
    iPoseProof (wp_raised (slots true) (predicate true) counts runtime receiver
      how client truth copy p p 8%nat four 7%nat four (test_four maximum report_seven true)
      with "Hfn Htruth Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (err) "($ & Hp & $)". by iFrame.
  Qed.
End Clients.
