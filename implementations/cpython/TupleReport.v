From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Reference Construction Stack.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSetRelease
  DiagnosticCall DiagnosticInternal IndexError TupleSetFrame TupleSet TupleReject TupleShared
  TupleAlloc TupleNewFrame TupleNew TupleCreate.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope Z_scope.

Section Report.
  Context `{Countable Id, !refinedcG Σ}.
  Variable effects : sequence_effects Id loc.
  Variable runtime : sequence_world Id -> option loc -> iProp Σ.

  Lemma report_shared d e :
    diagnostic_entries d (idx_bad_call (ts_index e)) -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d (idx_tuple_file (ts_index e)) 118
      (on_build_error effects SharedTuple) -∗ tuple_report effects runtime e true.
  Proof.
    iIntros "#Hentries #Haccess #Hinstall !>" (w) "Hw".
    by iApply (wp_internal_report with "Hentries Haccess Hinstall Hw").
  Qed.

  Variable building : array_kind -> loc -> Id -> list (option Id) -> iProp Σ.

  (* Unlike the reserve-only profile, formatting an internal diagnostic
     can leave a different heap, even when allocation was never attempted. *)
  Theorem wp_client_tuple_negative d e a client api iv n w :
    val_to_Z iv i64 = Some n -> n < 0 ->
    fntbl_entry client (impl_client_tuple_new api) -∗ tuple_new_entries e a api -∗
    diagnostic_entries d (tu_bad e) -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d (tu_file e) 38 (on_build_error effects NegativeSize) -∗
    runtime w None -∗ WP Call (Val client) [Val iv]
      {{ create_post (storage_construction effects) runtime building TuplePayload n w }}.
  Proof.
    iIntros (Hi Hn) "Hclient [Hapi Halloc] Hentries Haccess Hinstall Hw".
    iApply (wp_forward_scalar _ _ _ _ n with "Hclient"); try done.
    iApply (wp_PyTuple_New _ _ _ _ _ Hi with "Hapi"). rewrite decide_False; last lia.
    iApply (wp_tuple_alloc _ _ _ _ _ Hi with "Halloc").
    rewrite /tuple_request decide_True; last done.
    iPoseProof (wp_internal_report runtime d (tu_bad e) (tu_file e) 38 _ w ltac:(done)
      with "Hentries Haccess Hinstall Hw") as "Hbad".
    iApply (wp_wand with "Hbad"). iIntros (u) "H".
    iDestruct "H" as (err after Hreport) "Hw".
    iLeft. iSplit; first done. iExists NULL_loc, (Raised err), after. iSplit; first by iPureIntro; apply val_to_of_loc.
    iSplitR; first iApply wp_if_precond_null. iSplit.
    - iPureIntro. by apply BadSize.
    - by iFrame.
  Qed.
End Report.

Section Shared.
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
  Local Notation owned := (counted_owned γ ptr).

  Theorem wp_tuple_shared_report d e client api t flags :
    (∀ x w, on_item_release effects x w w) ->
    fntbl_entry client (impl_client_tuple_fill api) -∗ tuple_set_entries e api -∗
    list_release_entries token γ η ptr outside resident reserve effects (ts_xdec e) -∗
    diagnostic_entries d (idx_bad_call (ts_index e)) -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d (idx_tuple_file (ts_index e)) 118
      (on_build_error effects SharedTuple) -∗
    shared_tuple_spec model runtime (shared_receiver γ ptr t flags) owned client.
  Proof.
    iIntros (Hsame) "Hclient Hentries Hrelease Hbad Haccess Hinstall".
    iApply (wp_client_tuple_shared with "Hclient Hentries Hrelease"); first done.
    by iApply (report_shared with "Hbad Haccess Hinstall").
  Qed.
End Shared.
