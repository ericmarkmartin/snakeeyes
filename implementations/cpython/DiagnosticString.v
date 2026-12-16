From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Stack StackPair StackThree.
From SnakeEyes.CPython Require Import Fields Thread ReferenceWrappers MessageTest DiagnosticCode.

Local Open Scope string_scope.

Record string_helpers := StringHelpers {
  str_decode : loc; str_drop : loc; str_set : loc
}.

Definition string_body e :=
  impl__PyErr_SetString (str_decode e) (str_drop e) (str_set e).

Ltac string_jump :=
  iApply wps_goto; [rewrite /three_local_blocks /three_frame lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section String.
  Context `{!refinedcG Σ}.

  Definition string_message e t h (P : iProp Σ) v :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗ P) ∨
      (∃ msg, ⌜val_to_loc v = Some msg ∧ msg ≠ NULL_loc⌝ ∗ wp_if_precond msg ∗
        WP call_three (str_set e) t (val_of_loc h) msg {{ _,
          WP call_ptr (str_drop e) msg {{ _, P }} }}))%I.

  (* Conversion failure already supplies the exception. Only success
     reaches the setter and releases the temporary Unicode object. *)
  Theorem wp__PyErr_SetString e fn t h p (P : iProp Σ) :
    fntbl_entry fn (string_body e) -∗
    WP call_ptr (str_decode e) p {{ string_message e t h P }} -∗
    WP call_three fn t (val_of_loc h) p {{ _, P }}.
  Proof.
    iIntros "#Hfn Hdecode".
    iApply (wp_three_local void* "tstate" "exception" "string" "value" with "Hfn");
      [done|done|done|].
    iIntros (a b c tmp Ha Hb Hc) "Ha Hb Hc Htmp". string_jump.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_wand with "Hdecode"). iIntros (v) "[[%Hv Hdone]|H]".
    - iApply (wps_message_test _ _ _ _ _ _ _ _ Hv with "[] Htmp");
        first iApply wp_if_precond_null.
      iIntros (Htmp) "Htmp". rewrite decide_True; last done.
      string_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_reference _ _ _ Htmp Hv with "Htmp") as "Htmp". by iFrame.
    - iDestruct "H" as (msg [Hv Hnz]) "[Htest Hset]".
      iApply (wps_message_test _ _ _ _ _ _ _ _ Hv with "Htest Htmp").
      iIntros (Htmp) "Htmp". rewrite decide_False; last done.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      string_jump.
      iApply (wps_set_and_drop _ _ _ _ _ _ _ _ _ _ _ P Ha Hb Htmp with "Ha Hb Htmp Hset").
      iIntros "Ha Hb Htmp Hdone". iApply wps_return. by iFrame.
  Qed.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  Lemma wp_string_thread api fn get t h p w err (P : iProp Σ) :
    fntbl_entry api (impl_PyErr_SetString fn get) -∗ thread_get runtime get t -∗
    runtime w err -∗
    (runtime w err -∗ WP call_three fn t (val_of_loc h) p {{ _, P }}) -∗
    WP call_pair api h p {{ _, P }}.
  Proof.
    iIntros "Hfn Hget Hw Hcall".
    iApply (wp_pair_local void* "exception" "string" "tstate" with "Hfn"); [done|done|done|].
    iIntros (a b c Ha Hb) "Ha Hb Hc".
    iApply wps_goto; first by rewrite /pair_local_blocks lookup_fmap.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread with "Hget Hw Hc"). iIntros (Hc) "Hc Hw".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "(Hcall Hw)"). iIntros (u) "HP".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
  Qed.
End String.
