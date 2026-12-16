From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors FormattedErrors.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch CString Errors.
From SnakeEyes.CPython Require Import Fields Thread DiagnosticCall DiagnosticString
  DiagnosticServices ThreadInfoCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition null_interp_bytes : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$>
    String.list_ascii_of_string "no interpreter provided".

Section Diagnostic.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation model := (exceptions_api em).

  (* This defensive CPython branch lies outside the public contract
     for a known interpreter. Decoding or installing the message may
     itself fail, so return the setter's actual pending exception. *)
  Theorem wp_PyInterpreterState_GetID_null api cell h cls msg set e fn get tls t w :
    preserves_error_classes em -> class_valid (exceptions model) w cls ->
    fntbl_entry api (impl_PyInterpreterState_GetID cell msg set) -∗
    string_entries e set fn get tls -∗ thread_access runtime tls t -∗
    message_actions em runtime receiver owned e t -∗
    error_symbol cell h -∗ receiver h cls -∗ runtime w None -∗
    (runtime w None -∗ decode_message em runtime owned e msg null_interp_bytes w) -∗
    WP call_ptr api NULL_loc {{ v, ⌜v = i2v (-1) i64⌝ ∗
       error_symbol cell h ∗ receiver h cls ∗ cstring msg null_interp_bytes ∗
       raised_post runtime (set_string model cls null_interp_bytes w) }}.
  Proof.
    iIntros (Hkeep Hvalid) "Hfn Hset Htls Hactions Hcell Hclass Hw Hdecode".
    iApply (wp_pointer_blocks "interp" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_is_null; first apply val_to_of_loc. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_error_symbol cell h) as "#Hread".
    iApply ("Hread" with "Hcell"). iIntros "Hcell". iApply @wp_value.
    iPoseProof (wp_set_string_input em runtime receiver owned e set fn get tls t h msg cls
      null_interp_bytes w Hkeep Hvalid with "Hset Htls Hactions Hclass Hw Hdecode") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_operand.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    by iFrame.
  Qed.
End Diagnostic.
