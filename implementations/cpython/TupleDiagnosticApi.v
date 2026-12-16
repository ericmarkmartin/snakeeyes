From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Construction
  Errors FormattedErrors.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Array Reference.
From SnakeEyes.CPython Require Import Thread ReferenceCounts ReservePool IndexReadApi IndexError
  SequenceCheck ListRuntime ListSetRelease ListDiagnostics ListDiagnosticCounts DiagnosticLiteral DiagnosticServices
  TupleReadLoans TupleReadClients TupleSetFrame TupleSet TupleInvalid TupleDiagnostic.
From SnakeEyes.Examples.Indexed Require Import Code.
Require SnakeEyes.Examples.Construction.Code.

Local Open Scope Z_scope.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable em : error_format (sequence_world Id) Id loc.
  Variable cls : Id.
  Local Notation model := (exceptions_api em).
  Local Notation state := (list_runtime token γ η ptr outside resident).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation arrays := (storage_arrays effects).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).

  Definition index_reserve env msg bytes :=
    with_globals (literal_globals receiver cls (idx_error_cell env) (idx_exception env)
      msg bytes) reserve.

  Definition read_reserve env := index_reserve env (idx_tuple_message env) tuple_message_bytes.
  Definition assignment_reserve e :=
    index_reserve (ts_index e) (ts_message e) tuple_assignment_bytes.

  Hypothesis Hvalid : ∀ w, live (sequence_heap w) cls -> class_valid (exceptions model) w cls.
  Hypothesis Hkeep : preserves_error_classes em.
  Hypothesis Hrelease : message_effects effects em.

  Theorem wp_tuple_get_report env client api e fn get tls t q h ys flags p iv x w i :
    val_to_Z iv ssize_t = Some i ->
    literal_effect model cls tuple_message_bytes (on_index_error effects OutOfBounds) ->
    fntbl_entry client (impl_client_tuple_get api) -∗ read_entries TupleBorrow env api -∗
    string_entries e (idx_set_string env) fn get tls -∗
    thread_access reserve tls t -∗ list_text_helpers token γ η ptr outside resident reserve
      effects em e t -∗
    tuple_reader γ η ptr resident q h ys flags p x -∗ state (read_reserve env) w None -∗
    WP call_index client p iv {{ array_read_post arrays (state (read_reserve env))
      (tuple_reader γ η ptr resident q h ys flags) owned alive address TupleBorrow p ys x w i }}.
  Proof.
    iIntros (Hi Heffect) "Hclient Hget Hsetter Hthread Hhelpers Hp Hw".
    iApply (wp_client_tuple_get_at token γ η ptr outside resident (read_reserve env) effects
      q h ys flags env client api p iv x w i Hi with "Hclient Hget [Hsetter Hthread Hhelpers] Hp Hw").
    iIntros (_).
    iPoseProof (list_literal_live token γ η ptr outside resident reserve model cls
      (idx_error_cell env) (idx_exception env) (idx_tuple_message env) tuple_message_bytes Hvalid)
      as "#Haccess".
    iPoseProof (wp_list_set_string token γ η ptr outside resident reserve effects em
      _ _ _ _ _ _ Hkeep Hrelease with "Hsetter Hthread Hhelpers") as "Hapi".
    by iApply (tuple_read_errors with "Haccess Hapi").
  Qed.

  Theorem wp_tuple_invalid_report e client api flags str fn get tls t :
    feature flags (1 ≪ 26) = true ->
    literal_effect model cls tuple_assignment_bytes (on_build_error effects InvalidSlot) ->
    fntbl_entry client (Examples.Construction.Code.impl_client_tuple_fill api) -∗
    tuple_set_entries e api -∗ list_release_entries token γ η ptr outside resident
      (assignment_reserve e) effects (ts_xdec e) -∗
    string_entries str (idx_set_string (ts_index e)) fn get tls -∗
    thread_access reserve tls t -∗ list_text_helpers token γ η ptr outside resident reserve
      effects em str t -∗
    invalid_slot_spec token γ η ptr outside resident (assignment_reserve e) effects flags client.
  Proof.
    iIntros (Hflag Heffect) "Hclient Hentries Hrelease Hsetter Hthread Hhelpers".
    iApply (wp_client_tuple_invalid with "Hclient Hentries Hrelease"); [done|exact (proj1 Hrelease)|].
    iPoseProof (list_literal_live token γ η ptr outside resident reserve model cls
      (idx_error_cell (ts_index e)) (idx_exception (ts_index e)) (ts_message e)
      tuple_assignment_bytes Hvalid) as "#Haccess".
    iPoseProof (wp_list_set_string token γ η ptr outside resident reserve effects em
      _ _ _ _ _ _ Hkeep Hrelease with "Hsetter Hthread Hhelpers") as "Hapi".
    by iApply (tuple_invalid_report with "Haccess Hapi").
  Qed.
End Clients.
