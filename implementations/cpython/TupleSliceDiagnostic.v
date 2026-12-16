From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage
  Metadata FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Forward Slices UnicodeFormat.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime DiagnosticCall
  DiagnosticInternal DiagnosticFormatArgs DiagnosticFormat DiagnosticOutcome
  ListDiagnosticCounts ListDiagnosticFormat TupleSite TupleSliceFrame TupleSliceDispatch.
From SnakeEyes.Examples.Sequence Require Import Code Proof.
Require SnakeEyes.CAPI.VaList.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Reject.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable d : diagnostic_env.
  Variable step : W -> E -> W -> Prop.

  (* Neither the normalization helper nor the array source pointer is
     reached for a NULL receiver or a failed tuple feature check. *)
  Theorem wp_client_tuple_slice_rejected s client api p t flags iv jv i j w :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    reject_slice p flags = true ->
    fntbl_entry client (impl_client_tuple_slice api) -∗
    fntbl_entry api (get_slice_body s) -∗ slice_gate_entries s -∗
    diagnostic_entries d (cut_bad s) -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d (cut_file s) 435 step -∗
    slice_receiver p t flags -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_args p iv jv) {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
      slice_receiver p t flags ∗ ∃ err after, ⌜step w err after⌝ ∗ runtime after (Some err) }}.
  Proof.
    iIntros (Hi Hj Hreject) "Hfn Hapi Hgate Hdiag Haccess Hinstall Hview Hw".
    iApply (wp_forward bounds_args client api (slice_args p iv jv) with "Hfn");
      [check_forwarder|check_arguments|].
    iApply (wp_PyTuple_GetSlice s api p t flags iv jv i j _ Hi Hj with "Hapi Hgate Hview").
    iIntros "Hview". rewrite /slice_branch Hreject.
    iPoseProof (wp_internal_report runtime d (cut_bad s) (cut_file s) 435 step w ltac:(done)
      with "Hdiag Haccess Hinstall Hw") as "Hreport".
    iApply (wp_wand with "Hreport"). iIntros (r) "Herr". by iFrame.
  Qed.
End Reject.

Example bad_slice_text :
  diagnostic_content tuple_filename 435 = ascii "Objects/tupleobject.c:435: bad argument to internal function".
Proof. vm_compute. reflexivity. Qed.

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
  Local Notation site := (tuple_site_state token γ η ptr outside resident reserve d cls).
  Local Notation entries := (tuple_site_entries token γ η ptr outside resident reserve
    effects em d m unicode project).
  Local Notation services := (wp_tuple_site token γ η ptr outside resident reserve
    effects em d cls m unicode project).

  Theorem wp_client_tuple_slice_rendered e fn s client api p t flags iv jv i j w :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    reject_slice p flags = true -> message_effects effects em ->
    fntbl_entry client (impl_client_tuple_slice api) -∗
    fntbl_entry api (get_slice_body s) -∗ slice_gate_entries s -∗
    entries e fn (cut_bad s) (cut_file s) 435 -∗
    slice_receiver p t flags -∗ site (cut_file s) w None -∗
    WP Call (Val client) (Val <$> slice_args p iv jv) {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
      slice_receiver p t flags ∗ ∃ err after,
      ⌜diagnostic_outcome m em cls (cut_file s) tuple_filename 435
        (ascii "Objects/tupleobject.c:435: bad argument to internal function") w err after⌝ ∗
      site (cut_file s) after (Some err) }}.
  Proof.
    iIntros (Hi Hj Hreject Hrelease) "Hfn Hapi Hgate Hsite Hview Hw".
    iDestruct (services e fn _ (cut_file s) 435 ltac:(done) Hrelease with "Hsite")
      as "(Hdiag & Haccess & Hinstall)".
    iPoseProof (wp_client_tuple_slice_rejected (site (cut_file s)) d _
      s client api p t flags iv jv i j w Hi Hj Hreject
      with "Hfn Hapi Hgate Hdiag Haccess Hinstall Hview Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & $ & Herr)".
    iDestruct "Herr" as (err after Hstep) "Hw".
    iExists err, after. iFrame. iPureIntro.
    by apply (diagnostic_result _ _ _ _ _ _ _ _ _ _ bad_slice_text).
  Qed.
End Site.
