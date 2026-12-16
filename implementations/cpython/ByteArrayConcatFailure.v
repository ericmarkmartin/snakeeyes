From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import BufferCode BufferMethods BufferGetFrame BufferSelected
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatGet
  ByteArrayConcatError ByteArrayConcat.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Failure.
  Context `{!refinedcG Σ}.
  Implicit Types (Q P yes no : iProp Σ).

  (* A missing slot leaves every byte alone. For a failing custom slot
     the preservation of the sentinel is an explicit callback obligation.
     Q can include changes to an already exported buffer. *)
  Definition ac_refusal env h Q :=
    (get_missing_fields env h Q ∨
      ∃ target, buffer_loan h "bf_getbuffer" (Some target)
        (∀ v, ac_unused v -∗ WP get_call (fn_loc target) (h,v,i2v 0 i32) {{ r,
          ∃ n, ⌜int_value r n ∧ n ≠ 0⌝ ∗ ac_unused v ∗ Q }}))%I.

  Lemma ac_refuse env e h p Q yes no :
    fntbl_entry (ac_get e) (get_body env) -∗ fntbl_entry (get_type env) impl_Py_TYPE -∗
    ac_unused p -∗ ac_refusal env h Q -∗ (ac_unused p -∗ Q -∗ no) -∗
    ac_acquire e h p yes no.
  Proof.
    iIntros "Hfn Htype Hp [Hmissing|Hslot] Hnext".
    - iPoseProof (wp_get_missing env _ h p (i2v 0 i32) 0 _ eq_refl eq_refl
        with "Hfn Htype Hmissing") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv HQ]". iExists (-1).
      iSplit; first done. by iApply ("Hnext" with "Hp HQ").
    - iDestruct "Hslot" as (target) "Hloan".
      iApply (wp_get_selected env _ h p (i2v 0 i32) 0 target _ _ eq_refl eq_refl
        with "Hfn Htype Hloan"). iIntros "Hslot".
      iApply (wp_wand with "(Hslot Hp)"). iIntros (v) "(%n & [%Hv %Hn] & Hp & HQ)".
      iSplit; first by iPureIntro; exists n. iExists n. iSplit; first done.
      rewrite (bool_decide_true _ Hn). by iApply ("Hnext" with "Hp HQ").
  Qed.

  Lemma ac_after_report e h k P Q :
    ac_diagnostic e h k P -∗ (P -∗ Q) -∗ ac_diagnostic e h k Q.
  Proof.
    iIntros "[Htype Hdiag] Hnext". iFrame "Htype".
    iDestruct "Hdiag" as (exc t u left right) "[Hfields Hcall]".
    iExists exc, t, u, left, right. iFrame "Hfields". iIntros "Hfields".
    iApply (wp_wand with "(Hcall Hfields)"). by iIntros (r) "HP"; iApply "Hnext".
  Qed.

  Theorem wp_array_concat_left_failure client api e env h k Q :
    fntbl_entry client (Code.impl_client_array_concat api) -∗ fntbl_entry api (ac_body e) -∗
    fntbl_entry (ac_get e) (get_body env) -∗ fntbl_entry (get_type env) impl_Py_TYPE -∗
    ac_refusal env h (ac_diagnostic e h k Q) -∗
    WP call_pair client h k {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ Q }}.
  Proof.
    iIntros "Hclient Hfn Hget Htype Hfail".
    iApply (wp_client_array_concat (λ _ _ _, False%I) with "Hclient Hfn").
    iIntros (s) "Ha Hb". iApply (ac_refuse with "Hget Htype Ha Hfail").
    iIntros "Ha Hreport". iApply (ac_after_report with "Hreport"). iIntros "HQ".
    iApply (ac_skip with "Ha"). iApply (ac_skip with "Hb"). by iFrame.
  Qed.
End Failure.
