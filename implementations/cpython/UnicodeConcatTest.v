From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReserveCells UnicodeJoinFrame UnicodeJoinGuard UnicodeEnsure.

Local Open Scope Z_scope.

Section Test.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q yes no : iProp Σ).

  (* Success restores the observed fields. Failure can transfer those
     same fields to the formatter along with the type name. *)
  Definition uc_try e fmt p yes no :=
    (∃ P ok, uj_check (uc_common e) p P ok ∗ P ∗
      (P -∗ if ok then yes else uc_report_type e fmt p no))%I.

  Lemma uc_try_valid e fmt p P yes no :
    uj_check (uc_common e) p P true -∗ P -∗ (P -∗ yes) -∗ uc_try e fmt p yes no.
  Proof.
    iIntros "Hcheck HP Hnext". iExists P, true. by iFrame.
  Qed.

  Lemma uc_try_invalid e fmt p P yes no :
    uj_check (uc_common e) p P false -∗ P -∗
    (P -∗ uc_report_type e fmt p no) -∗ uc_try e fmt p yes no.
  Proof.
    iIntros "Hcheck HP Hnext". iExists P, false. by iFrame.
  Qed.

  Lemma uc_report_map e fmt p P Q :
    uc_report_type e fmt p P -∗ (P -∗ Q) -∗ uc_report_type e fmt p Q.
  Proof.
    iIntros "(%t & %name & %exc & %q & %S & Htype & HS & %Hcell & Hcell & Hname & Hcall) Hnext".
    iExists t, name, exc, q, S. iFrame. iSplit; first done.
    iIntros "HS Hcell Hname". iApply (wp_wand with "(Hcall HS Hcell Hname)").
    iIntros (v) "HP". by iApply "Hnext".
  Qed.

  Lemma wp_uc_try e p yes no :
    fntbl_entry (uc_ensure e) (uc_ensure_body e) -∗
    uc_try e (uc_left_format e) p yes no -∗
    WP call_ptr (uc_ensure e) p {{ v,
      (⌜v = i2v 0 i32⌝ ∗ yes) ∨ (⌜v = i2v (-1) i32⌝ ∗ no) }}.
  Proof.
    iIntros "Hfn (%P & %ok & Hcheck & HP & Hnext)".
    iApply (wp_ensure_unicode with "Hfn Hcheck HP"). iIntros "HP".
    iSpecialize ("Hnext" with "HP"). destruct ok.
    - by iLeft; iFrame.
    - iApply (uc_report_map with "Hnext"). iIntros "Hno". by iRight; iFrame.
  Qed.
End Test.
