From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Effects Calls.
From SnakeEyes.CAPI Require Import Calls.
From SnakeEyes.CPython Require Import Thread CompareFrame CompareIdentity CompareTruth CompareEnter
  RichCompare RichCompareBool CompareClients RichFrame RichModel RichDispatch.
From SnakeEyes.Examples.Calls Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable slots : rich_slots W O E.
  Variable truth : O -> effect W bool E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cmp : compare_symbols.
  Variable cb : bool_symbols.
  Variable env : rich_symbols.
  Variable t : loc.
  Variable entered : iProp Σ.

  Definition rich_implementation api : iProp Σ :=
    (compare_identity model runtime receiver ∗
      thread_get runtime (cmp_thread cmp) t ∗
      cmp_enter_spec model runtime nested cmp t entered ∗
      cmp_leave_spec runtime nested cmp t entered ∗
      fntbl_entry (cmp_dispatch cmp) (rich_body env) ∗
      rich_entries model slots nested receiver owned env t ∗
      cb_helpers truth release runtime owned cb ∗
      fntbl_entry (cb_compare cb) (compare_body cmp) ∗
      fntbl_entry api (compare_bool_body cb))%I.

  Lemma rich_implementation_entries api :
    rich_agreement model slots -> rich_implementation api -∗
    comparison_entries model truth release runtime nested receiver owned cmp cb t entered api.
  Proof.
    iIntros (Hagree) "(Hid & Hget & Henter & Hleave & Hfn & Hslots & Hhelpers & Hcmp & Hcb)".
    iPoseProof (wp_do_richcompare _ _ _ _ _ _ _ _ Hagree with "Hfn Hslots") as "Hdispatch".
    by iFrame.
  Qed.

  (* Both generated C clients now reach the actual slot dispatcher.
     Slot calls may return arbitrary objects, mutate the dispatch
     tables, raise, or leave a NotImplemented reference to consume. *)
  Theorem wp_dispatched_comparisons api client as_bool :
    rich_agreement model slots -> cb_cleanup model truth release ->
    rich_implementation api -∗
    fntbl_entry client (impl_client_compare (cb_compare cb)) -∗
    fntbl_entry as_bool (impl_client_compare_bool api) -∗
    comparison_spec runtime receiver owned model Rich client ∗
    comparison_spec runtime receiver owned model RichBool as_bool.
  Proof.
    iIntros (Hagree Hcleanup) "Hlib Hclient Hbool".
    iPoseProof (rich_implementation_entries _ Hagree with "Hlib") as "Hentries".
    by iApply (wp_linked_comparisons _ _ _ _ _ _ _ cmp cb t entered api client as_bool
      Hcleanup with "Hentries Hclient Hbool").
  Qed.
End Clients.
