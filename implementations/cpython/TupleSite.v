From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage
  Metadata FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Construction Status UnicodeFormat.
From SnakeEyes.CPython Require Import Thread ReferenceCounts ReservePool ListRuntime
  DiagnosticInternal DiagnosticFormatArgs DiagnosticFormat
  ListDiagnosticCounts ListDiagnosticFormat FormatErrorFrame.
Require SnakeEyes.CAPI.VaList.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Site.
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
  Variable d : diagnostic_env.
  Variable cls : Id.
  Variable m : model (sequence_world Id) Id loc loc.
  Variable unicode : loc -> Id -> iProp Σ.
  Variable project : VaList.projection Σ.
  Local Notation state := (list_runtime token γ η ptr outside resident).
  Local Notation runtime := (state reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation pool := (file_line_reserve γ ptr resident reserve d cls).
  Let raised file line := (diagnostic_raised file tuple_filename line m em cls).

  Definition tuple_site_state file := state (pool file tuple_filename).

  Definition tuple_site_entries e fn api file line :=
    (diagnostic_entries d api ∗ thread_access reserve (diag_tls d) (diag_thread d) ∗
     file_line_scope d project file line fn ∗ fntbl_entry fn (error_body e) ∗
     list_format_helpers token γ η ptr outside resident reserve effects em e (diag_thread d) ∗
     via_list m runtime receiver unicode owned project (format_make e))%I.

  Lemma wp_tuple_site e fn api file line :
    line ∈ i32 -> message_effects effects em ->
    tuple_site_entries e fn api file line -∗
    diagnostic_entries d api ∗ diagnostic_access (tuple_site_state file) d ∗
      diagnostic_install (tuple_site_state file) d file line (raised file line).
  Proof.
    iIntros (Hline Hrelease) "($ & Htls & Hscope & Hfn & Hhelpers & Hrender)".
    iSplitL "Htls"; first by iApply (file_line_access with "Htls").
    by iApply (wp_list_diagnostic_install with "Hscope Hfn Hhelpers Hrender").
  Qed.
End Site.
