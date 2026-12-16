From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Indexed Reference Errors.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral
  UnicodeSized UnicodeString UnicodeDiagnostic.
From SnakeEyes.Examples.Codecs Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition size_message (n : Z) :=
  if decide (n < 0) then ascii "Negative size passed to PyUnicode_FromStringAndSize"
  else ascii "NULL string with positive size with NULL passed to PyUnicode_FromStringAndSize".

Definition size_literal e (n : Z) :=
  if decide (n < 0) then us_negative e else us_null e.

Section Failure.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cls : O.
  Variable h : loc.
  Local Notation model := (exceptions_api em).
  Local Notation access := (literal_access model runtime inner receiver cls).
  Local Notation entries := (site_entries em inner receiver owned).

  (* No initialized source is needed for negative lengths. The
     positive-length NULL branch also returns before reading a byte. *)
  Theorem wp_client_unicode_size_failure_once s e u client api p iv n w :
    val_to_Z iv ssize_t = Some n -> n < 0 ∨ (p = NULL_loc ∧ n > 0) ->
    preserves_error_classes em ->
    fntbl_entry client (impl_client_sized_unicode api) -∗ fntbl_entry api (sized_body u) -∗
    access (us_system u) h (size_literal u n) (size_message n) -∗ site_input em inner receiver owned s e (us_set u)
      (size_literal u n) (size_message n) w -∗
    runtime w None -∗ WP call_index client p iv {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
      raised_post runtime (set_string model cls (size_message n) w) }}.
  Proof.
    iIntros (Hi Hbad Hkeep) "Hclient Hapi Haccess Hsite Hw".
    iApply (wp_forward_index _ _ _ _ n with "Hclient"); first done.
    iApply (wp_PyUnicode_FromStringAndSize u api p iv n _ Hi with "Hapi").
    have Hsize : character_count (size_message n) ≤ max_int i64.
    { rewrite /size_message. destruct (decide (n < 0)); done. }
    iPoseProof (wp_literal_once em runtime inner receiver owned cls
      (us_system u) h (size_literal u n) (size_message n) s e (us_set u) w
      Hsize Hkeep with "Haccess Hsite Hw") as "Hrun".
    iEval (rewrite /size_literal) in "Hrun". rewrite /sized_route.
    destruct (decide (n < 0)) as [Hneg|Hpos].
    - iApply (wp_wand with "Hrun"). by iIntros (v) "$".
    - destruct Hbad as [Hneg | [-> Hn]]; first done. iSplitR; first iApply wp_if_precond_null.
      destruct (decide (NULL_loc ≠ NULL_loc)); first done. destruct (decide (n > 0)); last done.
      iApply (wp_wand with "Hrun"). by iIntros (v) "$".
  Qed.

  Theorem wp_client_unicode_size_failure s e u client api p iv n w :
    val_to_Z iv ssize_t = Some n -> n < 0 ∨ (p = NULL_loc ∧ n > 0) ->
    preserves_error_classes em ->
    fntbl_entry client (impl_client_sized_unicode api) -∗ fntbl_entry api (sized_body u) -∗
    access (us_system u) h (size_literal u n) (size_message n) -∗ entries s e (us_set u) -∗
    runtime w None -∗ WP call_index client p iv {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
      raised_post runtime (set_string model cls (size_message n) w) }}.
  Proof.
    iIntros (Hi Hbad Hkeep) "Hclient Hapi Haccess Hsite Hw".
    iApply (wp_client_unicode_size_failure_once _ _ _ _ _ _ _ _ _ Hi Hbad Hkeep
      with "Hclient Hapi Haccess [Hsite] Hw").
    by iApply site_for_input.
  Qed.
End Failure.
