From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage
  Metadata FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Construction Status UnicodeFormat.
From SnakeEyes.CPython Require Import Thread ReferenceCounts ReservePool ListRuntime
  DiagnosticInternal DiagnosticFormatArgs DiagnosticFormat DiagnosticOutcome
  ListDiagnosticCounts ListDiagnosticFormat FormatErrorFrame TupleReadLoans IndexError
  TupleSetFrame TupleAlloc TupleCreate TupleReport TupleSelf.
From SnakeEyes.Examples.Construction Require Import Code.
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

  (* The rejected alias has an independent root. Its decrement cannot
     invoke a finalizer. This local profile records the identity effect
     only for that decrement. Message cleanup uses [effects] above. *)
  Local Definition site_profile file : sequence_effects Id loc :=
    {| family_class := family_class effects; on_index_error := on_index_error effects;
       on_build_error := λ why,
         match why with
         | NegativeSize => raised file 38
         | SharedTuple => raised file 118
         | other => on_build_error effects other
         end;
       on_item_release := λ _ w after, after = w;
       tuple_is_shared := tuple_is_shared effects |}.

  Theorem wp_tuple_self_rendered e fn client retain fill s api q h ys flags iv i x w :
    val_to_Z iv i64 = Some i -> ¬ resident x -> message_effects effects em ->
    self_entries client retain fill s api -∗
    tuple_site_entries e fn (idx_bad_call (ts_index s)) (idx_tuple_file (ts_index s)) 118 -∗
    tuple_reader γ η ptr resident q h ys flags (ptr x) x -∗
    tuple_site_state (idx_tuple_file (ts_index s)) w None -∗
    WP call_index client (ptr x) iv {{ v,
      tuple_reader γ η ptr resident q h ys flags (ptr x) x ∗ ∃ err after,
      ⌜diagnostic_outcome m em cls (idx_tuple_file (ts_index s)) tuple_filename 118
         (ascii "Objects/tupleobject.c:118: bad argument to internal function") w err after ∧
       contents (storage_arrays effects) TuplePayload after x = Some ys⌝ ∗
      int_result (tuple_site_state (idx_tuple_file (ts_index s))) status_code (Raised err) after v }}.
  Proof.
    iIntros (Hi Hnot Hrelease) "Hclient Hsite Hp Hw".
    set file := idx_tuple_file (ts_index s).
    iDestruct (wp_tuple_site e fn _ file 118 ltac:(done) Hrelease with "Hsite")
      as "(Hentries & Haccess & Hinstall)".
    iPoseProof (wp_client_tuple_self_report token γ η ptr outside resident (pool file tuple_filename)
      (site_profile file) d client retain fill s api q h ys flags iv i x w Hi Hnot eq_refl
      with "Hclient Hentries Haccess Hinstall Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ H]".
    iDestruct "H" as (err after [Hreject Hcontents]) "Hstatus".
    destruct Hreject as (mid & Heq & Hdiag). change (mid = w) in Heq. subst mid.
    iExists err, after. iSplit; last done.
    iPureIntro. split; last done.
    by apply (diagnostic_result _ _ _ _ _ _ _ _ _ _ shared_tuple_text).
  Qed.

  Theorem wp_tuple_negative_rendered e fn alloc a client api iv n w :
    val_to_Z iv i64 = Some n -> n < 0 -> message_effects effects em ->
    fntbl_entry client (impl_client_tuple_new api) -∗ tuple_new_entries alloc a api -∗
    tuple_site_entries e fn (tu_bad alloc) (tu_file alloc) 38 -∗
    tuple_site_state (tu_file alloc) w None -∗
    WP Call (Val client) [Val iv] {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ err after,
      ⌜diagnostic_outcome m em cls (tu_file alloc) tuple_filename 38
        (ascii "Objects/tupleobject.c:38: bad argument to internal function") w err after⌝ ∗
      tuple_site_state (tu_file alloc) after (Some err) }}.
  Proof.
    iIntros (Hi Hn Hrelease) "Hclient Hnew Hsite Hw".
    iDestruct (wp_tuple_site e fn _ (tu_file alloc) 38 ltac:(done) Hrelease with "Hsite")
      as "(Hentries & Haccess & Hinstall)".
    iPoseProof (wp_client_tuple_negative (site_profile (tu_file alloc)) (tuple_site_state (tu_file alloc))
      (λ _ _ _ _, emp%I) d alloc a client api iv n w Hi Hn
      with "Hclient Hnew Hentries Haccess Hinstall Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "H".
    iDestruct "H" as (p out after Hv) "(_ & %Hcreate & Hresult)".
    inversion Hcreate as [? ? Hpos _|err ? _ Hdiag|? ? Hpos _]; subst; try lia.
    iDestruct "Hresult" as "[-> Hw]". iSplit; first done.
    iExists err, after. iSplit; last done. iPureIntro.
    by apply (diagnostic_result _ _ _ _ _ _ _ _ _ _ negative_size_text).
  Qed.
End Site.
