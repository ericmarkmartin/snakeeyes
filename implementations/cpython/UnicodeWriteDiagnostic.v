From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors FormattedErrors Metadata StringMutation.
From SnakeEyes.CAPI Require Import Errors.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral BadArgument
  UnicodeSized UnicodeDiagnostic UnicodeReadDiagnostic UnicodeWriteFrame UnicodeWriteApi.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition write_failure why :=
  why = NotCompact ∨ why = InvalidIndex ∨ why = NotWritable ∨ why = TooWide.

Lemma write_failure_only {W O E} (model : mutation_model W O E) w x old i ch why :
  write_error model w x old i ch = Some why -> write_failure why.
Proof.
  rewrite /write_error /write_failure.
  destruct (limit model w x); [destruct (Indexed.at_index old i)|];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    inversion 1; auto.
Qed.

Definition write_bytes why :=
  match why with
  | NotCompact => bad_argument_bytes
  | InvalidIndex => char_index_message
  | NotWritable => ascii "Cannot modify a string currently used"
  | TooWide => ascii "character out of range"
  | _ => []
  end.

Definition write_symbol e bad why :=
  match why with
  | InvalidIndex => wr_index e
  | NotWritable => wr_system e
  | TooWide => wr_value e
  | _ => bad
  end.

Definition write_literal e bad why :=
  match why with
  | InvalidIndex => wr_index_message e
  | NotWritable => wr_locked e
  | TooWide => wr_value_message e
  | _ => bad
  end.

Section Messages.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable classes : problem -> O.
  Local Notation errors := (exceptions_api em).

  Definition write_exception why :=
    match why with NotCompact => builtin_class errors BadArgument | _ => classes why end.

  Definition write_raised why := set_string errors (write_exception why) (write_bytes why).

  (* The three explicit calls use PyErr_SetString. The type rejection
     obtains the thread and calls _PyErr_SetString through PyErr_BadArgument.
     Only the literal selected by the branch has to be available. *)
  Definition write_input e why w :=
    (∃ inner s u cell h msg,
      literal_access errors runtime inner receiver (write_exception why)
        (write_symbol e cell why) h (write_literal e msg why) (write_bytes why) ∗
      match why with
      | NotCompact => argument_input em inner receiver owned cell msg s u (wr_bad e) w
      | _ => site_input em inner receiver owned s u (wr_set e)
               (write_literal e msg why) (write_bytes why) w
      end)%I.

  Lemma wp_write_report e why w :
    write_failure why -> preserves_error_classes em ->
    write_input e why w -∗ runtime w None -∗
    write_report e why (raised_post runtime (write_raised why w)).
  Proof.
    iIntros (Hwhy Hkeep) "Hinput Hw".
    iDestruct "Hinput" as (inner s u cell h msg) "[Haccess Hsite]".
    destruct Hwhy as [-> | [-> | [-> | ->]]].
    - iPoseProof (wp_bad_argument_once em runtime inner receiver owned cell h msg s u (wr_bad e)
        w (write_raised NotCompact) Hkeep with "Haccess Hsite Hw") as "Hrun"; first by rewrite /literal_effect; intros.
      iApply (wp_wand with "Hrun"). by iIntros (r) "[_ $]".
    - by iApply (wp_literal_once em runtime inner receiver owned (classes InvalidIndex)
        (wr_index e) h (wr_index_message e) char_index_message s u (wr_set e) w
        ltac:(done) Hkeep with "Haccess Hsite Hw").
    - by iApply (wp_literal_once em runtime inner receiver owned (classes NotWritable)
        (wr_system e) h (wr_locked e) (write_bytes NotWritable) s u (wr_set e) w
        ltac:(done) Hkeep with "Haccess Hsite Hw").
    - by iApply (wp_literal_once em runtime inner receiver owned (classes TooWide)
        (wr_value e) h (wr_value_message e) (write_bytes TooWide) s u (wr_set e) w
        ltac:(done) Hkeep with "Haccess Hsite Hw").
  Qed.

  Variable model : mutation_model W O E.
  Variable handle : loc -> O -> cells -> iProp Σ.

  Definition write_errors_preserved :=
    ∀ w x old i ch why err after, storage_view model Characters w x old ->
      write_error model w x old i ch = Some why -> write_raised why w err after ->
      fail model why w err after ∧ storage_view model Characters after x old.

  Lemma write_reports_from_literals e :
    preserves_error_classes em -> write_errors_preserved ->
    (□ ∀ why w, ⌜write_failure why⌝ -∗ write_input e why w) -∗
    write_reports model runtime handle e.
  Proof.
    iIntros (Hkeep Hstate) "#Hsites !>". iIntros (p x old w i ch why Hview Herror) "Hp Hw".
    have Hwhy := write_failure_only _ _ _ _ _ _ _ Herror.
    iPoseProof (wp_write_report e why w Hwhy Hkeep with "(Hsites [//]) Hw") as "Hrun".
    iApply (write_report_wand with "Hrun"). iIntros "Hout".
    iDestruct "Hout" as (err after Hraise) "Hw".
    iExists err, after. iFrame. iPureIntro. by eapply Hstate.
  Qed.
End Messages.
