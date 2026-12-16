From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Reference Status Construction Stack.
From SnakeEyes.CPython Require Import Increment CountWord SizeDispatch SequenceCheck ReferenceCounts
  ReservePool ListRuntime ListSetRelease TupleSetFrame TupleUnique TupleSet TupleAliases TupleReject TupleShared TupleReadLoans
  ListDeleteRelease.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope Z_scope.

Section Alias.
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

  (* The same object serves as receiver and incoming value. The second
     root triggers the uniqueness failure and is itself consumed. The
     first root then rules out finalization of the receiver. *)
  Theorem wp_tuple_reject_self e client api q h ys flags iv i x w :
    val_to_Z iv i64 = Some i -> ¬ resident x -> on_item_release effects x w w ->
    fntbl_entry client (impl_client_tuple_fill api) -∗ tuple_set_entries e api -∗
    guarded_drop (ts_xdec e) -∗ tuple_report effects runtime e true -∗
    tuple_reader γ η ptr resident q h ys flags (ptr x) x -∗ root γ x -∗ runtime w None -∗
    WP call_three client (ptr x) iv (ptr x) {{ v,
       tuple_reader γ η ptr resident q h ys flags (ptr x) x ∗ ∃ err after,
       ⌜reject_item model SharedTuple x w err after ∧
         contents (storage_arrays effects) TuplePayload after x = Some ys⌝ ∗
       int_result runtime status_code (Raised err) after v }}.
  Proof.
    iIntros (Hi Hresident Hsame) "Hclient Hfn Hdrop #Hreport Hreader Hin Hw".
    iDestruct "Hreader" as "([_ [Hkeep|%Hx]] & Hpub & %Hflag & #Hb & Htype & Hflags & Hsize & Hitems)";
      last by contradiction.
    iApply (wp_forward_three _ _ (IntOp i64) with "Hclient");
      [exact (val_to_Z_length _ _ _ Hi)|exact (mem_cast_id_int _ _ _ Hi)|].
    iApply (wp_shared_check token γ η ptr outside resident reserve (ptr (sequence_class h))
      flags e api (ptr x) iv i (ptr x) x w _ Hi
      with "Hfn [Hkeep Hin Htype Hflags] Hw").
    { rewrite /shared_receiver. by iFrame. }
    iIntros "(_ & Hkeep & Hin & _ & Htype & Hflags) Hw".
    iPoseProof (wp_guarded_drop_rooted with "Hdrop Hin Hw Hkeep") as "Hdrop".
    iApply (wp_wand with "Hdrop").
    iIntros (u) "[Hw Hkeep]". iApply (wp_wand with "(Hreport Hw)").
    iIntros (r) "H". iDestruct "H" as (err after Herr) "Hw".
    iAssert (tuple_reader γ η ptr resident q h ys flags (ptr x) x)
      with "[Hkeep Hpub Htype Hflags Hsize Hitems]" as "Hreader".
    { rewrite /tuple_reader /tuple_fields. iSplitL "Hkeep".
      - iSplit; first done. by iLeft.
      - by iFrame "Hb ∗". }
    iDestruct (tuple_reader_contents token γ η ptr outside resident reserve effects
      with "Hreader Hw") as %Hitems.
    iFrame "Hreader". iExists err, after. iSplit.
    - iPureIntro. split; last done. by exists w.
    - by iFrame.
  Qed.
End Alias.
