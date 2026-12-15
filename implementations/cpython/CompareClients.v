From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Truth Calls Methods MethodComparison.
From SnakeEyes.CAPI Require Import Truth Calls.
From SnakeEyes.CPython Require Import TruthCode TruthDispatch Truth
  CompareFrame CompareIdentity CompareTruth CompareEnter RichCompare RichCompareBool.
From SnakeEyes.Examples.Calls Require Import Code Proof.

Section Truth.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable slots : W -> O -> option S * option S.
  Variable boolean : S -> (bool + addr)%type.
  Variable length : S -> addr.
  Variable test : S -> O -> effect W bool E.
  Variable size : S -> O -> effect W (length_value (max_int ssize_t)) E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  (* Discharge the ordinary truth dependency with the previously
     verified dispatcher, using the strong result as its receiver. *)
  Lemma wp_cb_is_true env lib :
    truth_heap slots boolean length runtime owned lib -∗
    truth_handlers slots boolean length test size runtime owned -∗
    fntbl_entry (cb_is_true env) (truth_body lib) -∗
    fntbl_entry (type_api lib) impl_Py_TYPE -∗
    cb_truth (truth_call slots test size) runtime owned env.
  Proof.
    iIntros "Hheap Hhandlers Htruth Htype".
    iPoseProof (wp_truth_export _ _ _ _ _ _ _ lib IsTrue _ _
      with "Hheap Hhandlers Htruth Htype [//]") as "#Hcall".
    iIntros "!>" (r z w) "Hz Hw".
    iApply (wp_wand with "(Hcall Hz Hw)"). iIntros (v) "Hout".
    iDestruct "Hout" as (out after Htruth) "Hresult".
    destruct out.
    all: iDestruct "Hresult" as "(%Hv & $ & Hw)";
      iExists _, after; iSplit; [done|by iFrame].
  Qed.
End Truth.

Lemma method_cb_cleanup {W S E} `{Countable Id}
    (methods : method_model W Id S E) (protocol : comparison_protocol W Id E) :
  cb_cleanup (method_comparisons methods protocol)
    (result_truth protocol) (release_comparison protocol).
Proof. by intros z w out after Hrun. Qed.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable truth : O -> effect W bool E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cmp : compare_symbols.
  Variable env : bool_symbols.
  Variable t : loc.
  Variable entered : iProp Σ.

  Definition comparison_entries api : iProp Σ :=
    (compare_identity model runtime receiver ∗
      cmp_helpers model runtime nested receiver owned cmp t entered ∗
      cb_helpers truth release runtime owned env ∗
      fntbl_entry (cb_compare env) (compare_body cmp) ∗
      fntbl_entry api (compare_bool_body env))%I.

  Theorem wp_compare_entries api :
    cb_cleanup model truth release -> comparison_entries api -∗
    comparison_spec runtime receiver owned model Rich (cb_compare env) ∗
    comparison_spec runtime receiver owned model RichBool api.
  Proof.
    iIntros (Hcleanup) "(#Hid & Hhelpers & Hbool & Hfn & Hcb)".
    iPoseProof (cmp_identity_inputs with "Hid") as "Hlive".
    iPoseProof (wp_PyObject_RichCompare with "Hlive Hhelpers Hfn") as "#Hcompare".
    iFrame "Hcompare".
    by iApply (wp_PyObject_RichCompareBool _ _ _ _ _ _ env _ Hcleanup
      with "Hid Hbool Hcompare Hcb").
  Qed.

  Theorem wp_linked_comparisons api client as_bool :
    cb_cleanup model truth release -> comparison_entries api -∗
    fntbl_entry client (impl_client_compare (cb_compare env)) -∗
    fntbl_entry as_bool (impl_client_compare_bool api) -∗
    comparison_spec runtime receiver owned model Rich client ∗
    comparison_spec runtime receiver owned model RichBool as_bool.
  Proof.
    iIntros (Hcleanup) "Hentries Hclient Hbool".
    iDestruct (wp_compare_entries _ Hcleanup with "Hentries") as "[Hcmp Hcb]".
    iSplitL "Hcmp Hclient".
    - by iApply (wp_comparison _ _ _ _ Rich with "Hclient Hcmp").
    - by iApply (wp_comparison _ _ _ _ RichBool with "Hbool Hcb").
  Qed.
End Clients.
