From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Truth Condition.
From SnakeEyes.Iris Require Import Contract Condition.
From SnakeEyes.CAPI Require Import Unary Binary Binding Size Truth Reference.
Require SnakeEyes.CAPI.Construction.
From SnakeEyes.Examples.Length Require Import Code Proof.

Local Notation maximum := (max_int ssize_t).

Section Body.
  Context `{!refinedcG Σ} {E : Type}.
  Local Notation ask api := (truth_binding (Exception:=E) IsTrue api).
  Local Notation guard truth size := (Condition.guard (ask truth) (size_binding size)).
  Local Notation retain api := (projected_binding (call_ptr api) id).
  Local Notation nil := (val_of_loc NULL_loc).
  Local Notation select truth copy how := (Condition.select nil (ask truth) (retain copy) how).

  Lemma guard_body client truth size p (Φ : api_result Z E -> iProp Σ) :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    run (guard truth size) p Φ -∗ WP call_ptr client p {{ v, ∃ out,
      ⌜val_to_Z v ssize_t = Some (encode_result id (-1) out).1⌝ ∗ Φ out }}.
  Proof.
    iIntros "Hfn H". iApply (wp_client_guarded_length with "Hfn").
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as ([[|]|e] Hv) "H".
    - iExists 1. iSplit; first done. iRight. iSplit; first done.
      iApply (wp_wand with "H"). iIntros (u) "H". iDestruct "H" as (n Hn) "H".
      iExists (integer n). iFrame. by destruct n.
    - iExists 0. iSplit; first done. iLeft. iSplit; first by iLeft.
      iIntros (u Hu). iExists (Returned 0). by iFrame.
    - iExists (-1). iSplit; first done. iLeft. iSplit; first by iRight.
      iIntros (u Hu). iExists (Raised e). by iFrame.
  Qed.

  Lemma select_body how client truth copy p q (Φ : val -> iProp Σ) :
    fntbl_entry client (operand_body how truth copy) -∗
    run (select truth copy how) (p,q) Φ -∗ WP call_pair client p q {{ Φ }}.
  Proof.
    iIntros "Hfn H". iApply (wp_client_operand with "Hfn").
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as ([b|e] Hv) "H".
    - iExists (bool_to_Z b). iSplit; first by destruct b.
      iRight. iExists b. by iFrame.
    - iExists (-1). iSplit; first done. iLeft. by iFrame.
  Qed.
End Body.

Section Clients.
  Context `{!refinedcG Σ} {W O E Method : Type}.
  Variable slots : W -> O -> option Method * option Method.
  Variable bool_method : Method -> O -> effect W bool E.
  Variable length_method : Method -> O -> effect W (length_value maximum) E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation test := (truth_call slots bool_method length_method).
  Local Notation ask api := (truth_binding (Exception:=E) IsTrue api).
  Local Notation truth_api := (truth_spec slots bool_method length_method runtime receiver IsTrue).
  Local Notation loan := (Construction.loan receiver).
  Local Notation incoming := (Construction.incoming owned).
  Local Notation retain api := (projected_binding (call_ptr api) id).
  Local Notation nil := (val_of_loc NULL_loc).

  Context {Slot : Type}.
  Variable lookup : W -> O -> option Slot.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : Slot -> O -> effect W (length_value maximum) E.
  Local Notation count := (length_call maximum lookup missing invoke).
  Local Notation length_api := (size_spec lookup missing invoke runtime receiver).
  Local Notation action := (Condition.guarded test count).

  Lemma wp_guard client truth size p x w :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    truth_api truth -∗ length_api size -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ∃ out after, ⌜action x w out after⌝ ∗
      ⌜val_to_Z v ssize_t = Some (encode_result id (-1) out).1⌝ ∗
      receiver p x ∗ runtime after (pending out) }}.
  Proof.
    iIntros "Hfn Htruth Hsize Hp Hw".
    iEval (rewrite truth_spec_equiv) in "Htruth". iEval (rewrite size_spec_equiv) in "Hsize".
    iPoseProof (guard_spec runtime receiver test count (ask truth) (size_binding size)
      with "Htruth Hsize") as "#Hguard".
    iPoseProof (guard_body client truth size p (unary_post runtime receiver action p x w)
      with "Hfn (Hguard Hp Hw)") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hz after Hstep) "[Hp Hw]". iExists out,after. by iFrame.
  Qed.

  Lemma wp_guard_at client truth size p x w answer after :
    effect_at (action x) w answer after ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    truth_api truth -∗ length_api size -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (encode_result id (-1) answer).1⌝ ∗
      receiver p x ∗ runtime after (pending answer) }}.
  Proof.
    iIntros (Hdone) "Hfn Htruth Hsize Hp Hw".
    iPoseProof (wp_guard client truth size p x w with "Hfn Htruth Hsize Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out last Hstep) "H".
    destruct (proj1 (Hdone _ _) Hstep) as [-> ->]. done.
  Qed.

  Lemma live_test truth :
    truth_api truth -∗ unary_spec runtime loan test (ask truth).
  Proof.
    iIntros "Htruth". iEval (rewrite truth_spec_equiv) in "Htruth".
    iDestruct "Htruth" as "#Htruth".
    iIntros "!>" (p x w) "[%Hnz Hp] Hw".
    iApply (run_wand (ask truth) with "(Htruth Hp Hw)"). iIntros (out) "H".
    iDestruct "H" as (last Hstep) "[Hp Hw]". iExists last. by iFrame.
  Qed.

  Local Notation retained := (Condition.retained pointer_value incoming nil).
  Local Notation selected how p q r :=
    (match r with Returned b => pick how p q b | Raised _ => NULL_loc end).

  Lemma retained_value how p q x y r v last :
    retained how p q x y r v -∗ runtime last (pending r) -∗
    ⌜val_to_loc v = Some (selected how p q r)⌝ ∗
    new_ref_result runtime owned (chosen how x y r) last v.
  Proof.
    destruct r as [b|e].
    - iIntros "[%Hv Hin] Hw". destruct Hv as [Hv Hnz]. iSplit; first done.
      iDestruct "Hin" as (r [Hr _]) "Hr". rewrite val_to_of_loc in Hr. injection Hr as <-.
      iSplitL "Hr"; last done. iExists (pick how p q b). by iFrame.
    - iIntros "-> Hw". iFrame. by rewrite /new_ref_result /= val_to_of_loc.
  Qed.

  (* The context can contain either two independent permissions or
     just one permission for aliased arguments. *)
  Lemma wp_select how client truth copy frame p q x y w :
    lends loan frame p x -> lends loan frame q y ->
    fntbl_entry client (operand_body how truth copy) -∗ truth_api truth -∗
    newref_spec runtime receiver owned copy -∗ frame -∗ runtime w None -∗
    WP call_pair client p q {{ v, ∃ r after,
      ⌜test x w r after ∧ operand test how x y w (chosen how x y r) after⌝ ∗
      ⌜val_to_loc v = Some (selected how p q r)⌝ ∗ frame ∗
      new_ref_result runtime owned (chosen how x y r) after v }}.
  Proof.
    iIntros (Hl Hr) "Hfn Htruth Hcopy Hframe Hw".
    iPoseProof (live_test truth with "Htruth") as "Hask".
    iEval (rewrite Construction.retain_item_spec_equiv) in "Hcopy".
    iPoseProof (Condition.select_spec runtime loan pointer_value incoming nil test
      (ask truth) (retain copy) how frame p q x y w Hl Hr with "Hask Hcopy Hframe Hw") as "H".
    iApply (select_body (E:=E) with "Hfn").
    iApply (run_wand (Condition.select nil (ask truth) (retain copy) how) with "H").
    iIntros (v) "H". iDestruct "H" as (r after Hrun) "(Hr & Hframe & Hw)".
    iDestruct (retained_value how p q x y r v after with "Hr Hw") as "[Hv Href]".
    iExists r,after. iFrame. iPureIntro. split; first done.
    apply operand_exact. by exists r.
  Qed.

  Lemma wp_select_at how client truth copy frame p q x y w answer after :
    lends loan frame p x -> lends loan frame q y -> effect_at (test x) w answer after ->
    fntbl_entry client (operand_body how truth copy) -∗ truth_api truth -∗
    newref_spec runtime receiver owned copy -∗ frame -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_loc v = Some (selected how p q answer)⌝ ∗
      frame ∗ new_ref_result runtime owned (chosen how x y answer) after v }}.
  Proof.
    iIntros (Hl Hr Hdone) "Hfn Htruth Hcopy Hframe Hw".
    iPoseProof (wp_select how client truth copy frame p q x y w Hl Hr
      with "Hfn Htruth Hcopy Hframe Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r last [Hstep _]) "H".
    destruct (proj1 (Hdone _ _) Hstep) as [-> ->]. done.
  Qed.

  Lemma wp_alias how client truth copy p x w b after :
    effect_at (test x) w (Returned b) after ->
    fntbl_entry client (operand_body how truth copy) -∗ truth_api truth -∗
    newref_spec runtime receiver owned copy -∗ loan p x -∗ runtime w None -∗
    WP call_pair client p p {{ v, ⌜val_to_loc v = Some p⌝ ∗ loan p x ∗
      optional_ref owned (Some x) v ∗ runtime after None }}.
  Proof.
    iIntros (Htest) "Hfn Htruth Hcopy Hp Hw".
    iPoseProof (wp_select_at how client truth copy (loan p x) p p x x w (Returned b) after
      (Condition.same loan p x) (Condition.same loan p x) Htest
      with "Hfn Htruth Hcopy Hp Hw") as "H".
    by destruct how, b.
  Qed.

  (* The skipped call needs no length contract. A failed truth test
     likewise needs no reference service or second receiver loan. *)
  Lemma wp_early client truth size p x w answer after :
    effect_at (test x) w answer after -> answer <> Returned true ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗ truth_api truth -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v ssize_t = Some (encode_result (truth_int IsTrue) (-1) answer).1⌝ ∗
      receiver p x ∗ runtime after (pending answer) }}.
  Proof.
    iIntros (Hdone Hskip) "Hfn #Htruth Hp Hw".
    iApply (wp_client_guarded_length with "Hfn").
    iApply (wp_wand with "(Htruth Hp Hw)"). iIntros (v) "H".
    iDestruct "H" as (out mid Hstep) "H".
    destruct (proj1 (Hdone _ _) Hstep) as [-> ->].
    destruct answer as [[|]|e]; first done.
    - iDestruct "H" as "(%Hv & Hp & Hw)". iExists 0. iSplit; first done.
      iLeft. iSplit; first by iLeft. iIntros (u Hu). by iFrame.
    - iDestruct "H" as "(%Hv & Hp & Hw)". iExists (-1). iSplit; first done.
      iLeft. iSplit; first by iRight. iIntros (u Hu). by iFrame.
  Qed.

  Lemma wp_raised how client truth copy p q x w e after :
    effect_at (test x) w (Raised e) after ->
    fntbl_entry client (operand_body how truth copy) -∗ truth_api truth -∗
    receiver p x -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜v = nil⌝ ∗ receiver p x ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hdone) "Hfn #Htruth Hp Hw".
    iApply (wp_client_operand with "Hfn").
    iApply (wp_wand with "(Htruth Hp Hw)"). iIntros (v) "H".
    iDestruct "H" as (out mid Hstep) "H".
    destruct (proj1 (Hdone _ _) Hstep) as [-> ->].
    iDestruct "H" as "(%Hv & Hp & Hw)". iExists (-1). iSplit; first done. iLeft. by iFrame.
  Qed.
End Clients.
