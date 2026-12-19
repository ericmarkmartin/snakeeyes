From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors FormattedErrors.
From SnakeEyes.CAPI Require Import Errors.
From SnakeEyes.CPython Require Import DiagnosticServices UnicodeModifiable UnicodeMutable UnicodeWrite
  UnicodeWriteDiagnostic UnicodePrivateFailure UnicodeWriteEqualFailure.
From SnakeEyes.Examples.WriteEqual Require Import Code Body.

Local Open Scope Z_scope.

Section Failures.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Theorem wp_write_equal_diagnostic client equal store e m links p iv cv q nv i ch n
      c flags data why classes w :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch -> val_to_Z nv i64 = Some n ->
    private_problem c data i ch = Some why -> preserves_error_classes em ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_entries e m links store c -∗ mutable_text p (mo_base m) c flags data -∗
    write_input em runtime receiver owned classes e why w -∗ runtime w None -∗
    WP write_equal client p iv cv q nv {{ v,
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ mutable_text p (mo_base m) c flags data ∗
      raised_post runtime (write_raised em classes why w) }}.
  Proof.
    iIntros (Hi Hch Hn Hwhy Hkeep) "Hfn Hentries Hrow Hinput Hw".
    iApply (wp_write_equal_failure client equal store e m links p iv cv q nv i ch n
      c flags data why _ Hi Hch Hn Hwhy with "Hfn Hentries Hrow").
    have Herr := private_failure _ _ _ _ _ Hwhy.
    iApply (wp_write_report with "Hinput Hw"); last done. rewrite /write_failure. tauto.
  Qed.
End Failures.
