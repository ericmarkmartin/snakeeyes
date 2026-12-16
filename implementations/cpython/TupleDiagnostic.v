From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Construction SequenceStorage Errors.
From SnakeEyes.CAPI Require Import Binary CString Errors.
From SnakeEyes.CPython Require Import DiagnosticCall DiagnosticLiteral IndexError IndexReadApi
  ListSetError TupleSetFrame TupleReject.

Definition tuple_assignment_bytes : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$>
    String.list_ascii_of_string "tuple assignment index out of range".

Section Index.
  Context `{Countable Id, !refinedcG Σ}.
  Variable effects : sequence_effects Id loc.
  Variable model : error_model (sequence_world Id) Id loc.
  Variable runtime inner : sequence_world Id -> option loc -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable cls : Id.
  Local Notation access := (literal_access model runtime inner receiver cls).
  Local Notation compatible := (literal_effect model cls).
  Local Notation setter := (set_string_spec model inner receiver).

  Theorem tuple_read_errors env :
    compatible tuple_message_bytes (on_index_error effects OutOfBounds) ->
    access (idx_error_cell env) (idx_exception env) (idx_tuple_message env)
      tuple_message_bytes -∗
    setter (idx_set_string env) -∗
    read_errors (storage_arrays effects) runtime TuplePayload env.
  Proof.
    iIntros (Hcompatible) "#Haccess #Hset". iSplit.
    - iIntros "!>" (w) "Hw".
      iDestruct (literal_loan with "Haccess Hw") as "([%Hl Hsym] & Hmsg & Hclose)".
      iDestruct "Hsym" as (q) "Hsym". iSplit; first done.
      iExists q. iFrame "Hsym Hmsg". iIntros "Hsym Hmsg".
      iApply ("Hclose" with "[Hsym] Hmsg"). iSplit; first done. by iExists q.
    - iIntros "!>" (w) "Hw".
      by iApply (wp_literal_set with "Haccess Hset Hw").
  Qed.

  Theorem tuple_invalid_report e :
    compatible tuple_assignment_bytes (on_build_error effects InvalidSlot) ->
    access (idx_error_cell (ts_index e)) (idx_exception (ts_index e)) (ts_message e)
      tuple_assignment_bytes -∗
    setter (idx_set_string (ts_index e)) -∗ tuple_report effects runtime e false.
  Proof.
    iIntros (Hcompatible) "#Haccess #Hset". iIntros "!>" (w) "Hw".
    by iApply (wp_literal_report with "Haccess Hset Hw").
  Qed.
End Index.
