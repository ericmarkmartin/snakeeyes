From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Representation Errors FormattedErrors.
From SnakeEyes.CAPI Require Import Nullary Errors.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral UnicodeString
  UnicodeDiagnostic UTF8ASCII UTF8Final UTF8Diagnostic BadArgument.
From SnakeEyes.Examples.Errors Require Import Code.

Lemma ascii_bad_argument : Forall ascii_range bad_argument_bytes.
Proof. apply checked_ascii. vm_compute. done. Qed.

Section Input.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cell h msg : loc.
  Local Notation model := (exceptions_api em).
  Local Notation codec := (message_codec model).
  Local Notation cls := (builtin_class model BadArgument).

  Definition ascii_argument s u api e core rt w :=
    argument_site em inner receiver owned cell msg s u api
      (ascii_input codec inner owned e (str_stateful u) core rt msg bad_argument_bytes w).

  Lemma ascii_argument_input s u api e core rt w :
    ascii_codec_effect codec -> ascii_argument s u api e core rt w -∗
    argument_input em inner receiver owned cell msg s u api w.
  Proof.
    iIntros (Heffect) "($ & $ & $ & $ & $ & $ & $ & Hinput)".
    by iApply (ascii_input_final _ _ _ _ _ _ _ _ _ _ Heffect ascii_bad_argument with "Hinput").
  Qed.

  Theorem wp_client_bad_argument_ascii s u e client api core rt w :
    preserves_error_classes em -> ascii_codec_effect codec ->
    fntbl_entry client (impl_client_bad_argument api) -∗
    literal_access model runtime inner receiver cls cell h msg bad_argument_bytes -∗
    ascii_argument s u api e core rt w -∗ runtime w None -∗
    WP Call (Val client) [] {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      raised_post runtime (set_string model cls bad_argument_bytes w) }}.
  Proof.
    iIntros (Hkeep Heffect) "Hclient Haccess Hsite Hw".
    iApply (wp_forward_nullary with "Hclient").
    iApply (wp_bad_argument_once em runtime inner receiver owned cell h msg s u api w
      (set_string model cls bad_argument_bytes) Hkeep with "Haccess [Hsite] Hw").
    - rewrite /literal_effect. by intros.
    - by iApply (ascii_argument_input with "Hsite").
  Qed.
End Input.
