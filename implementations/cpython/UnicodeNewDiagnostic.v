From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Reference Errors.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral UnicodeDiagnostic
  UnicodeNewFrame UnicodeNewRequest UnicodeSelection UnicodeNew.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition new_message m :=
  if decide (m > 1114111) then ascii "invalid maximum character passed to PyUnicode_New"
  else ascii "Negative size passed to PyUnicode_New".

Definition new_literal e m :=
  if decide (m > 1114111) then nu_bad_maximum e else nu_bad_size e.

Section Diagnostic.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cls : O.
  Variable h : loc.
  Local Notation model := (exceptions_api em).
  Local Notation access := (literal_access model runtime inner receiver cls).

  (* One site handles both diagnostics, even if the caller supplied
     both invalid arguments. The size-zero fast path never reaches it. *)
  Theorem wp_new_diagnostic s d e api v u n m w :
    val_to_Z v i64 = Some n -> val_to_Z u u32 = Some m ->
    n ≠ 0 -> m > 1114111 ∨ n < 0 -> preserves_error_classes em ->
    fntbl_entry api (new_body e) -∗
    access (nu_system e) h (new_literal e m) (new_message m) -∗
    site_input em inner receiver owned s d (nu_setstring e) (new_literal e m) (new_message m) w -∗
    runtime w None -∗ WP Call (Val api) [Val v; Val u] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗
      raised_post runtime (set_string model cls (new_message m) w) }}.
  Proof.
    iIntros (Hv Hu Hn Hbad Hkeep) "Hapi Haccess Hsite Hw".
    iApply (wp_PyUnicode_New _ _ _ _ _ _ _ Hv Hu with "Hapi").
    have Hsize : character_count (new_message m) ≤ max_int i64.
    { rewrite /new_message. destruct (decide (m > 1114111)); done. }
    iPoseProof (wp_literal_once em runtime inner receiver owned cls
      (nu_system e) h (new_literal e m) (new_message m) s d (nu_setstring e) w
      Hsize Hkeep with "Haccess Hsite Hw") as "Hrun".
    iEval (rewrite /new_literal) in "Hrun".
    rewrite /new_route /new_request. destruct (decide (n = 0)); first done.
    destruct (decide (m > 1114111)).
    - iApply (wp_wand with "Hrun"). by iIntros (r) "$".
    - rewrite /new_attempt. destruct (decide (n < 0)); last lia.
      iApply (wp_wand with "Hrun"). by iIntros (r) "$".
  Qed.
End Diagnostic.
