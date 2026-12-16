From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Status.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRetain Retain
  ListBuilderClients TupleReadLoans TupleSetFrame TupleSet TupleReject TupleRejectSelf
  ListDeleteRelease DiagnosticInternal TupleReport IndexError.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Local Open Scope Z_scope.

Section Self.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation model := (storage_construction effects).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (counted_owned γ ptr).

  Definition self_entries client retain fill e api :=
    (fntbl_entry client (impl_client_tuple_self retain fill) ∗
     list_new_reference retain ∗ fntbl_entry fill (impl_client_tuple_fill api) ∗
     tuple_set_entries e api ∗ guarded_drop (ts_xdec e))%I.

  Definition self_result q h ys flags x w v :=
    (tuple_reader γ η ptr resident q h ys flags (ptr x) x ∗ ∃ err after,
      ⌜reject_item model SharedTuple x w err after ∧
        contents (storage_arrays effects) TuplePayload after x = Some ys⌝ ∗
      int_result runtime status_code (Raised err) after v)%I.

  (* The generated client creates the second root itself. This proof
     also applies when no other reference to the tuple exists on entry. *)
  Theorem wp_client_tuple_self client retain fill e api q h ys flags iv i x w :
    val_to_Z iv i64 = Some i -> ¬ resident x -> on_item_release effects x w w ->
    self_entries client retain fill e api -∗ tuple_report effects runtime e true -∗
    tuple_reader γ η ptr resident q h ys flags (ptr x) x -∗ runtime w None -∗
    WP call_index client (ptr x) iv {{ self_result q h ys flags x w }}.
  Proof.
    iIntros (Hi Hresident Hsame) "(Hclient & Hretain & Hfill & Hfn & Hdrop) Hreport Hr Hw".
    iApply (wp_tuple_self_calls _ _ _ _ _ _ _ Hi with "Hclient").
    iDestruct "Hretain" as (helper inc) "(Hapi & Href & Hinc)".
    iPoseProof (wp_Py_NewRef runtime receiver owned retain helper inc
      with "Hapi Href Hinc []") as "#Hretain".
    { by iApply list_argument_counts. }
    iDestruct "Hr" as "[Hp Hrow]".
    iAssert (⌜(ptr x).2 ≠ 0⌝)%I as %Hnz.
    { iDestruct "Hrow" as "(_ & _ & Hb & _)".
      iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
      iPureIntro. change (1 ≤ (ptr x).2) in Hlo. lia. }
    iPoseProof ("Hretain" $! (ptr x) x w None with "[Hp] Hw") as "Hrun"; first by iFrame.
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & [_ Hp] & Hin & Hw)".
    iDestruct "Hin" as (p [Hp _]) "[_ Hin]". iSplit; first done.
    iApply (wp_tuple_reject_self token γ η ptr outside resident reserve effects e fill api
      q h ys flags iv i x w Hi Hresident Hsame with "Hfill Hfn Hdrop Hreport [Hp Hrow] Hin Hw").
    by iFrame.
  Qed.

  Theorem wp_client_tuple_self_report d client retain fill e api q h ys flags iv i x w :
    val_to_Z iv i64 = Some i -> ¬ resident x -> on_item_release effects x w w ->
    self_entries client retain fill e api -∗
    diagnostic_entries d (idx_bad_call (ts_index e)) -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d (idx_tuple_file (ts_index e)) 118
      (on_build_error effects SharedTuple) -∗
    tuple_reader γ η ptr resident q h ys flags (ptr x) x -∗ runtime w None -∗
    WP call_index client (ptr x) iv {{ self_result q h ys flags x w }}.
  Proof.
    iIntros (Hi Hresident Hsame) "Hentries Hdiag Haccess Hinstall Hp Hw".
    iPoseProof (report_shared with "Hdiag Haccess Hinstall") as "Hreport".
    by iApply (wp_client_tuple_self with "Hentries Hreport Hp Hw").
  Qed.
End Self.
