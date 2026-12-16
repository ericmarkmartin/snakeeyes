From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Truth Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodExamples TruthAppend.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Truth.
From SnakeEyes.CPython Require Import SizeDispatch TruthCode TruthOps TruthDispatch Truth.
From SnakeEyes.Examples.Length Require Import Code Proof PairedDispatch MethodLoan MethodGraph
  PairedTruth TruthFields.

Definition test_targets (nb : addr) (mp : option addr) (sq : addr) k :=
  match k with BooleanTable => Some nb | MappingTable => mp | SequenceTable => Some sq end.
Definition ordinary_pointer (env : truth_symbols) (p : loc) :=
  p.2 ≠ (true_object env).2 ∧ p.2 ≠ (false_object env).2 ∧ p.2 ≠ (none_object env).2.

Lemma select_test env p nb mp sq :
  ordinary_pointer env p -> truth_route_at env p (test_targets nb mp sq) = Test nb.
Proof. intros [Ht [Hf Hn]]. rewrite /truth_route_at. by repeat case_bool_decide. Qed.

Section Callback.
  Context `{!refinedcG Σ}.
  Variable env : truth_symbols.
  Variable p t : loc.
  Variable tables : table_kind -> loc.
  Variable nb : addr.
  Variable mp : option addr.
  Variable sq : addr.
  Local Notation targets := (test_targets nb mp sq).
  Local Notation path := (ThroughSequence t (tables SequenceTable)).
  Local Notation view := (truth_fields env p t tables targets).
  Local Notation world := (sequence_state nat).
  Local Notation limit := (max_int ssize_t).
  Local Notation success := (Returned false : api_result bool nat).
  Local Notation failure := (Raised 5%nat : api_result bool nat).
  Local Notation trace op r w := (append_test_run limit op r w).

  (* The size and truth dispatchers need the same receiver header.
     Lend it with the sequence table to the existing append proof. *)
  Definition other_fields := other_truth_fields env t tables targets.

  Lemma split_truth_fields :
    view ⊣⊢ route_view path p sq ∗ other_fields.
  Proof. by apply split_sequence_target. Qed.

  Definition direct_entries api append :=
    (fntbl_entry api (truth_body env) ∗ fntbl_entry (type_api env) impl_Py_TYPE ∗
      fntbl_entry (fn_loc nb) (impl_client_append_box_truth append))%I.

  Definition callback_entries op api entry client append :=
    (truth_client_entry op client entry ∗ truth_export op api entry ∗ direct_entries api append)%I.

  Definition truth_response op (ok err : iProp Σ) v :=
    (other_fields ∗
      ((⌜trace op success after_method ∧ val_to_Z v i32 = Some (truth_int op false)⌝ ∗ ok) ∨
       (⌜trace op failure before_method ∧ val_to_Z v i32 = Some (-1)⌝ ∗ err)))%I.

  Variable K : world -> option nat -> iProp Σ.
  Hypothesis ordinary : ordinary_pointer env p.

  Theorem wp_truth_from_append_via op api client append :
    truth_relay (E := nat) p op api client -∗ direct_entries api append -∗ view -∗ append_once K p path sq append -∗
    WP call_ptr client p {{ truth_response op (K after_method None) (K before_method (Some 5%nat)) }}.
  Proof.
    iIntros "Hrelay (Hapi & Htype & Hfn) Hview Happ".
    set post := λ r : api_result bool nat,
      (other_fields ∗ ((⌜r = success⌝ ∗ K after_method None) ∨
        (⌜r = failure⌝ ∗ K before_method (Some 5%nat))))%I.
    iPoseProof (wp_truth_direct env p t tables targets api _ post
      with "Hapi Htype Hview Happ [Hfn]") as "Hraw".
    { iIntros "Hview Happ". rewrite (select_test _ _ _ _ _ ordinary) /follow.
      iEval (rewrite split_truth_fields) in "Hview". iDestruct "Hview" as "[Hroute Hother]".
      iApply (wp_client_append_box_truth with "Hfn").
      iApply (wp_wand with "(Happ Hroute)"). iIntros (v) "[[%Hv HK]|[%Hv HK]]".
      - iExists success. iSplit; first done. iFrame "Hother". iLeft. by iFrame.
      - iExists failure. iSplit; first done. iFrame "Hother". iRight. by iFrame. }
    iSpecialize ("Hrelay" $! post with "Hraw").
    iApply (wp_wand with "Hrelay"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "[$ [[-> HK]|[-> HK]]]".
    - iLeft. iFrame. iPureIntro. split; last done. apply append_test_exact. by left.
    - iRight. iFrame. iPureIntro. split; last done. apply append_test_exact. by right.
  Qed.

  Theorem wp_truth_from_append op api entry client append :
    callback_entries op api entry client append -∗ view -∗ append_once K p path sq append -∗
    WP call_ptr client p {{ truth_response op (K after_method None) (K before_method (Some 5%nat)) }}.
  Proof.
    iIntros "(Hclient & Hentry & Hrest)".
    iPoseProof (relay_client (E := nat) p op api entry client with "Hclient Hentry") as "Hrelay".
    by iApply (wp_truth_from_append_via op api client append with "Hrelay Hrest").
  Qed.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation held := (root γ 3%nat).
  Local Notation seq items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).

  Definition truth_graph items w err :=
    (held ∗ core w err ∗ seq items w ∗ K w err)%I.

  Theorem wp_truth_from_graph_via op api client append :
    truth_relay (E := nat) p op api client -∗ direct_entries api append -∗ view -∗ append_once K p path sq append -∗
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    WP call_ptr client p {{ truth_response op
      (truth_graph [4%nat;4%nat;3%nat] after_method None)
      (truth_graph receiver_items before_method (Some 5%nat)) }}.
  Proof.
    iIntros "Hrelay Hentries Hview Happ Hx Hw Hseq".
    iApply wp_fupd.
    iPoseProof (wp_truth_from_append_via with "Hrelay Hentries Hview Happ") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "[Hother [[%Hv HK]|[%Hv HK]]]".
    - iMod (record_self_edge with "Hx Hw Hseq") as "(Hx & Hw & Hseq)".
      iModIntro. iFrame "Hother". iLeft. by iFrame.
    - iMod (raise_fault with "Hw") as "Hw".
      iModIntro. iFrame "Hother". iRight. by iFrame.
  Qed.

  Theorem wp_truth_from_graph op api entry client append :
    callback_entries op api entry client append -∗ view -∗ append_once K p path sq append -∗
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    WP call_ptr client p {{ truth_response op
      (truth_graph [4%nat;4%nat;3%nat] after_method None)
      (truth_graph receiver_items before_method (Some 5%nat)) }}.
  Proof.
    iIntros "(Hclient & Hentry & Hrest)".
    iPoseProof (relay_client (E := nat) p op api entry client with "Hclient Hentry") as "Hrelay".
    by iApply (wp_truth_from_graph_via op api client append with "Hrelay Hrest").
  Qed.
End Callback.
