From SnakeEyes.Runtime Require Import Result Truth Length ContainerSize.
From SnakeEyes.Palladium Require Import TruthPriorityRun.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Truth.
From SnakeEyes.CPython Require Import SizeDispatch TruthCode TruthOps TruthDispatch Payload
  BuiltinLength ListCells ListLength.
From SnakeEyes.Examples.Length Require Import Code Proof TruthFields TruthCallback.

(* No boolean method. IsTrue consults the mapping length first.
   This list subtype's sequence length is free to differ. *)
Definition mapping_targets (mp : addr) (sq : option addr) k :=
  match k with BooleanTable => None | MappingTable => Some mp | SequenceTable => sq end.

Lemma select_mapping_truth env p mp sq :
  ordinary_pointer env p -> truth_route_at env p (mapping_targets mp sq) = LengthTest mp.
Proof. intros [Ht [Hf Hn]]. rewrite /truth_route_at. by repeat case_bool_decide. Qed.

Section Mapping.
  Context `{!refinedcG Σ}.
  Variable env : truth_symbols.
  Variable p t : loc.
  Variable tables : table_kind -> loc.
  Variable mp : addr.
  Variable sq : option addr.
  Hypothesis ordinary : ordinary_pointer env p.
  Local Notation targets := (mapping_targets mp sq).
  Local Notation fields := (truth_fields env p t tables targets).
  Local Notation limit := (max_int ssize_t).

  Definition mapping_entries api helpers : iProp Σ :=
    (fntbl_entry api (truth_body env) ∗ fntbl_entry (type_api env) TruthCode.impl_Py_TYPE ∗
      builtin_helpers helpers ListItems ∗ fntbl_entry (fn_loc mp) (builtin_body helpers ListItems))%I.

  (* Read through the actual list_length body and its two size helpers.
     Return the writable cell so the next method can resize the list. *)
  Lemma wp_stored_truth api helpers n :
    0 <= n <= limit ->
    mapping_entries api helpers -∗ fields -∗ list_size_cell p n -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some (truth_int IsTrue (negb (Z.eqb n 0)))⌝ ∗
      fields ∗ list_size_cell p n }}.
  Proof.
    iIntros (Hbound) "(Hapi & Htype & Hhelpers & Hfn) Hfields Hn".
    set post := λ out : api_result bool nat,
      (⌜out = Returned (negb (Z.eqb n 0))⌝ ∗ fields ∗ list_size_cell p n)%I.
    iPoseProof (wp_truth_direct env p t tables targets api _ post
      with "Hapi Htype Hfields Hn [Hhelpers Hfn]") as "Hcall".
    { iIntros "Hfields Hn". rewrite (select_mapping_truth _ _ _ _ ordinary) /follow.
      iPoseProof (read_list_length_mut _ _ p n with "Hhelpers Hfn") as "#Hread".
      iApply ("Hread" with "Hn"). iIntros (v Hv) "Hn".
      iExists (Returned (make_length n Hbound)). iFrame. done. }
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(-> & $ & $)". done.
  Qed.

  Lemma wp_guard_from_count client api size helpers n (Φ : val -> iProp Σ) :
    0 <= n <= limit ->
    fntbl_entry client (impl_client_guarded_length api size) -∗
    mapping_entries api helpers -∗ fields -∗ list_size_cell p n -∗
    (fields -∗ list_size_cell p n -∗
      if Z.eqb n 0 then ∀ v, ⌜val_to_Z v ssize_t = Some 0⌝ -∗ Φ v
      else WP call_ptr size p {{ Φ }}) -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros (Hn) "Hclient Hentries Hfields Hn HK".
    iApply (wp_client_guarded_length with "Hclient").
    iPoseProof (wp_stored_truth api helpers n Hn with "Hentries Hfields Hn") as "Htruth".
    iApply (wp_wand with "Htruth"). iIntros (v) "(%Hv & Hfields & Hn)".
    iSpecialize ("HK" with "Hfields Hn").
    destruct (Z.eqb n 0).
    - iExists 0. iSplit; first done. iLeft. iFrame. by iLeft.
    - iExists 1. iSplit; first done. iRight. by iFrame.
  Qed.

  (* There is no precondition on PyObject_Size or the sequence callback. *)
  Theorem wp_empty_guard client api size helpers :
    fntbl_entry client (impl_client_guarded_length api size) -∗
    mapping_entries api helpers -∗ fields -∗ list_size_cell p 0 -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 0 ∧
      guarded_run limit empty_before (Returned 0) empty_before⌝ ∗ fields ∗ list_size_cell p 0 }}.
  Proof.
    iIntros "Hclient Hentries Hfields Hn".
    iApply (wp_guard_from_count with "Hclient Hentries Hfields Hn"); first by split.
    iIntros "Hfields Hn". iIntros (v Hv). iFrame. iPureIntro.
    split; first done. by apply skip_size.
  Qed.
End Mapping.
