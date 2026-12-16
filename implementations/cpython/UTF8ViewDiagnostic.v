From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors FormattedErrors StringBuffers.
From SnakeEyes.CAPI Require Import Binary Errors Forward StringBuffers.
From SnakeEyes.CPython Require Import BadArgument DiagnosticServices DiagnosticLiteral UTF8ViewFrame
  UTF8ViewExport UTF8ViewSlot.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Section Diagnostic.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation errors := (exceptions_api em).
  Local Notation wrong := (builtin_class errors Errors.BadArgument).
  Local Notation effect := (fail model ExpectedText).

  (* No writer or cache-access entry is needed here. The only decoding
     done in this path is for the diagnostic itself. *)
  Theorem wp_client_utf8_wrong client api e p q old w cell h msg site u :
    preserves_error_classes em -> literal_effect errors wrong bad_argument_bytes effect ->
    fntbl_entry client (impl_client_utf8 api) -∗ fntbl_entry api (view_body e) -∗
    view_checks e -∗ view_receiver p false -∗ size_out q old None -∗
    literal_access errors runtime inner receiver wrong cell h msg bad_argument_bytes -∗
    argument_input em inner receiver owned cell msg site u (ve_bad e) w -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
      view_receiver p false ∗ view_written q old (-1) ∗ raised_post runtime (effect w) }}.
  Proof.
    iIntros (Hkeep Heffect) "Hclient Hapi Hchecks Htype Hslot Haccess Hinput Hw".
    iApply (wp_forward [("receiver", PtrOp); ("length", PtrOp)]
      client api [val_of_loc p; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iPoseProof (wp_view_export _ _ _ _ _ false
      (λ k n, (⌜k = NULL_loc ∧ n = -1⌝ ∗ view_receiver p false ∗ raised_post runtime (effect w))%I)
      with "Hapi Hchecks [//] Htype Hslot [Haccess Hinput Hw]") as "Hcall".
    { iIntros "Htype". iPoseProof (wp_bad_argument_once em runtime inner receiver owned
        cell h msg site u (ve_bad e) w _ Hkeep Heffect with "Haccess Hinput Hw") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "[_ $]". by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (v) "(%k & %n & -> & Hwritten & %Heq & $ & $)".
    destruct Heq as [-> ->]. by iFrame.
  Qed.
End Diagnostic.
