From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory SequenceStorage FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
Require SnakeEyes.Iris.Indicator SnakeEyes.Iris.MessageError.
From SnakeEyes.CAPI Require Import FormatAlerts UnicodeFormat.
From SnakeEyes.CPython Require Import Thread Clear ReservePool ReferenceCounts ListRuntime
  ListDiagnostics ListDiagnosticCounts DiagnosticCall DiagnosticInternal DiagnosticFormat
  FormatErrorFrame FormatError FormatErrorApi.
Require SnakeEyes.CAPI.VaList.

Section Sequence.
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
  Local Notation state := (list_runtime token γ η ptr outside resident).
  Local Notation runtime := (state reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (counted_owned γ ptr).

  (* A reserve-only clear can mutate the reserve pool while preserving
     all public sequence rows. The model must allow that case. *)
  Lemma list_format_reset e t release_old :
    (∀ old w, clear em old w w) ->
    clear_at reserve release_old (format_clear e) t -∗
    Iris.Indicator.clear_spec runtime (clear em) (reset e t).
  Proof.
    iIntros (Hclear) "#Hclear". iIntros "!>" (w err) "Hw".
    iDestruct "Hw" as (roots pool Hlive) "(Hs & Hcounts & Hupper & Hrows & Hr)".
    iApply (wp_wand with "(Hclear Hr)"). iIntros (v) "H".
    iDestruct "H" as (pool' _) "Hr". iExists w. iSplit.
    - iPureIntro. destruct err; [apply Hclear|done].
    - iExists roots, pool'. by iFrame.
  Qed.

  Definition list_format_helpers e t :=
    (Iris.Indicator.clear_spec runtime (clear em) (reset e t) ∗
     MessageError.set_spec em runtime (present receiver) owned (set_message e t) ∗
     list_message_entries token γ η ptr outside resident reserve effects (format_decref e))%I.

  Lemma list_format_services e t :
    message_effects effects em -> list_format_helpers e t -∗
    services runtime receiver owned em e t.
  Proof.
    iIntros (Hmessage) "(Hclear & Hset & Hdrop)".
    iSplitL "Hclear"; first done. iSplit; first iApply list_message_test.
    iSplitL "Hset"; first done. by iApply (list_message_release with "Hdrop").
  Qed.

  Variable d : diagnostic_env.
  Variable cls : Id.
  Variable file : loc.
  Variable bytes : list Z.

  Local Notation symbol := (error_symbol (diag_cell d) (diag_system d)).
  Local Notation assets := (diagnostic_assets d file bytes receiver cls).

  Definition file_line_reserve := with_globals (symbol ∗ assets)%I reserve.
  Local Notation outer := (state file_line_reserve).

  Lemma file_line_access :
    thread_access reserve (diag_tls d) (diag_thread d) -∗ diagnostic_access outer d.
  Proof.
    iIntros "#Htls". iSplit.
    - iApply list_thread_access. by iApply globals_thread_access.
    - iIntros "!>" (w) "Hw".
      iEval (rewrite /file_line_reserve list_runtime_globals) in "Hw".
      iDestruct "Hw" as "[[$ Hassets] Hw]". iIntros "Hsym".
      rewrite /file_line_reserve list_runtime_globals. by iFrame.
  Qed.

  Lemma file_line_window : ⊢ diagnostic_window d file bytes runtime receiver cls outer.
  Proof.
    iIntros "!>" (w) "Hw".
    iEval (rewrite /file_line_reserve list_runtime_globals) in "Hw".
    iDestruct "Hw" as "[[Hsym $] $]". iIntros (after err) "Hassets Hw".
    rewrite /file_line_reserve list_runtime_globals. by iFrame.
  Qed.

  Variable m : model (sequence_world Id) Id loc loc.
  Variable unicode : loc -> Id -> iProp Σ.
  Variable project : VaList.projection Σ.

  Theorem wp_list_diagnostic_install e fn line :
    line ∈ i32 -> message_effects effects em ->
    file_line_scope d project file line fn -∗ fntbl_entry fn (error_body e) -∗
    list_format_helpers e (diag_thread d) -∗
    via_list m runtime receiver unicode owned project (format_make e) -∗
    diagnostic_install outer d file line (diagnostic_raised file bytes line m em cls).
  Proof.
    iIntros (Hline Hrelease) "Hscope Hfn Hhelpers Hrender".
    iPoseProof (list_format_services _ _ Hrelease with "Hhelpers") as "Hservices".
    iPoseProof file_line_window as "#Hwindow".
    iApply (wp_file_line_install with "Hscope Hwindow Hfn Hservices Hrender"); auto.
  Qed.
End Sequence.
