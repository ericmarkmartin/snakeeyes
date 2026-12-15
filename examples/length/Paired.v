From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Length SharedLength ObservedLength Examples Counterexamples Append AppendExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Size Mutation Binding Status Keyed.
From SnakeEyes.Examples.Length Require Import Code Proof.

(* This file is the common client of the two bindings. Only the
   Caesium side encodes exceptions as -1 and accepts pointer evidence. *)
Definition abi_length (out : outcome nat) :=
  match out with Returned z => z | Raised _ => (-1)%Z end.

Local Notation limit := (max_int ssize_t).
Local Notation model := (sequence_model limit 5%nat).
Local Notation world := (sequence_state nat).
Local Notation api := (size_spec (lookup_length model) (missing_length model) (invoke_length model)).

Section Shared.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable runtime : world -> option nat -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation seq := (sequence_type γ η).
  Hypothesis expose_graph : ∀ w, runtime w None -∗ core w None.

  Lemma wp_call_size_observed size p x w header family items known :
    api runtime receiver size -∗ seq header family items known w x -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr size p {{ v, ∃ out,
      ⌜val_to_Z v ssize_t = Some (abi_length out)⌝ ∗
      observed_sequence limit 5%nat γ η x header family items known w out ∗
      receiver p x ∗ runtime w (pending_error out) }}.
  Proof.
    iIntros "Hsize Hseq Hp Hw".
    iEval (rewrite size_spec_equiv) in "Hsize".
    iPoseProof (run_observed_size limit 5%nat γ η runtime receiver (size_binding size)
      p x w header family items known expose_graph with "Hsize Hseq Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hr) "(Hout & Hp & Hw)".
    iExists (length_result r). iFrame "Hout Hp". destruct r; by iFrame.
  Qed.

  (* Palladium performs y = x, the named callback f(y), and the
     length read. The generated C wrapper starts at its length read
     with the same post-callback world and a clear indicator. Since
     this profile's length operation leaves the world unchanged, the
     shared observation identifies both the value and the indicator. *)
  Theorem wp_length_paired client size p family f items known out σ :
    size_case family f items known -> size_trace limit family f out σ ->
    fntbl_entry client (impl_client_length size) -∗ api runtime receiver size -∗
    seq receiver_header family items known σ.1 3%nat -∗
    receiver p 3%nat -∗ runtime σ.1 None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (abi_length out)⌝ ∗
      seq receiver_header family items known σ.1 3%nat ∗ receiver p 3%nat ∗ runtime σ.1 σ.2 }}.
  Proof.
    iIntros (Hcase Htrace) "Hclient Hsize Hseq Hp Hw".
    destruct (observed_length_trace limit family f items known out σ Hcase Htrace)
      as [[Hpending _] [[Hresult _] _]].
    iApply (wp_client_length with "Hclient").
    iPoseProof (wp_call_size_observed with "Hsize Hseq Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hr) "([%Hobs Hseq] & Hp & Hw)".
    destruct Hobs as [Hresult' _]. replace r with out in * by congruence.
    rewrite Hpending. by iFrame.
  Qed.

  Example wp_pair_append client size p :
    fntbl_entry client (impl_client_length size) -∗ api runtime receiver size -∗
    seq receiver_header ListPayload [4%nat;4%nat;3%nat] (Some StoredLength) after_append 3%nat -∗
    receiver p 3%nat -∗ runtime after_append None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 3⌝ ∗
      seq receiver_header ListPayload [4%nat;4%nat;3%nat] (Some StoredLength) after_append 3%nat ∗
      receiver p 3%nat ∗ runtime after_append None }}.
  Proof.
    apply (wp_length_paired client size p ListPayload AppendSelf _ _ (Returned 3)
      (after_append,None) AppendedCase).
    apply (observed_callback_trace limit ListPayload AppendSelf after_append).
    by exists receiver_header, receiver_items.
  Qed.

  Example wp_pair_missing client size p :
    fntbl_entry client (impl_client_length size) -∗ api runtime receiver size -∗
    seq receiver_header TuplePayload receiver_items None after_missing 3%nat -∗
    receiver p 3%nat -∗ runtime after_missing None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      seq receiver_header TuplePayload receiver_items None after_missing 3%nat ∗
      receiver p 3%nat ∗ runtime after_missing (Some 5%nat) }}.
  Proof.
    apply (wp_length_paired client size p TuplePayload Reconfigure _ _ (Raised 5%nat)
      (after_missing,Some 5%nat) (UnknownCase _)).
    exact (observed_callback_trace limit TuplePayload Reconfigure after_missing (conj eq_refl eq_refl)).
  Qed.
  Local Notation shape := (seq receiver_header ListPayload).
  Local Notation direct := (Some StoredLength).
  Local Notation initial := (initial_state ListPayload).
  Local Notation trace := (size_trace limit ListPayload TryAppendSelf).

  Definition paired_append p (v : val) :=
    (∃ out after,
      ⌜trace out (after,pending_error out) ∧ append_result out (after,pending_error out) ∧
        val_to_Z v ssize_t = Some (abi_length out)⌝ ∗
      shape (match out with Returned _ => [4%nat;4%nat;3%nat] | Raised _ => receiver_items end)
        direct after 3%nat ∗ receiver p 3%nat ∗ receiver p 3%nat ∗
      runtime after (pending_error out))%I.

  (* Both clients start at the same pre-call world. Every completed
     execution of this C wrapper has a matching named trace, including
     a failed resize that bypasses the length operation. The caller
     supplies two handle permissions for the one pointer and a single
     mutable list permission. *)
  Theorem wp_pair_try_append client append size p :
    fntbl_entry client (impl_client_append_length append size) -∗
    append_spec (with_list γ η runtime 3%nat) receiver (append_arrays 5%nat) append -∗
    api runtime receiver size -∗ shape receiver_items direct initial 3%nat -∗
    receiver p 3%nat -∗ receiver p 3%nat -∗ runtime initial None -∗
    WP call_ptr client p {{ paired_append p }}.
  Proof.
    iIntros "Hclient Happ Hsize Hseq Hp Hq Hw".
    iApply (wp_client_append_length with "Hclient").
    iEval (rewrite append_spec_equiv) in "Happ".
    iPoseProof (run_self_append 5%nat γ η runtime receiver (int_binding status_code (key_expr append))
      p 3%nat initial receiver_header receiver_items direct expose_graph
      with "Happ Hseq Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv after Hstep) "(Hseq & Hp & Hq & Hw)".
    destruct Hstep as (h & xs & Hrow & cases).
    have Hrow' : payloads (storage initial) !! 3%nat =
        Some (receiver_header, Published ListPayload receiver_items) by done.
    rewrite Hrow' in Hrow. injection Hrow as <- <-.
    destruct cases as [[-> ->]|[-> ->]].
    - iLeft. iSplit; first done.
      iPoseProof (wp_call_size_observed with "Hsize Hseq Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (r) "H".
      iDestruct "H" as (result Hr) "([%Hobs Hseq] & Hp & Hw)".
      destruct Hobs as [_ Hpred]. change (result = Returned 3) in Hpred. subst result.
      have Htrace := try_append_success limit ltac:(done).
      iExists (Returned 3), after_append. iFrame "Hseq Hp Hq Hw".
      iPureIntro. split; first done. split; last done.
      by apply (try_append_result limit).
    - iRight. iSplit; first done.
      have Htrace := try_append_failure limit.
      iExists (Raised 5%nat), initial. iFrame "Hseq Hp Hq Hw".
      iPureIntro. split; first done. split; last done.
      by apply (try_append_result limit).
  Qed.
End Shared.

(* A closed dispatch witness for one specific slot. The generated
   forwarding function stands in for the Size selector only on this
   admitted domain. Its callee really is the generated box_length. *)
Section Box.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable denotes : loc -> nat -> iProp Σ.
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation shape :=
    (sequence_type γ η receiver_header TuplePayload receiver_items (Some (Override 7))).

  Definition selected_receiver p x :=
    (⌜x = 3%nat ∧ p.2 ≠ 0⌝ ∗ denotes p x ∗ root γ x)%I.
  Definition selected_state w err :=
    (⌜effective_slot w 3%nat = Some (Override 7)⌝ ∗ core w err)%I.

  Lemma selected_graph w : selected_state w None -∗ core w None.
  Proof. by iIntros "[_ $]". Qed.

  Lemma generated_box_size size box :
    fntbl_entry size (impl_client_length box) -∗ fntbl_entry box impl_box_length -∗
    api selected_state selected_receiver size.
  Proof.
    iIntros "#Hsize #Hbox !>" (p x w) "[%Hptr Hp] [%Hslot Hw]".
    destruct Hptr as [-> Hnz].
    iApply (wp_client_length with "Hsize"). iApply (wp_box_length with "Hbox").
    iExists 7, None, w. iSplit; first done. iSplit.
    - iPureIntro. exists (checked_length limit 5%nat 7). split; last done.
      eapply Dispatch with (s := Override 7); [exact Hslot|done].
    - rewrite /selected_receiver /selected_state. by iFrame.
  Qed.

  Theorem wp_pair_generated_box client size box p :
    fntbl_entry client (impl_client_length size) -∗
    fntbl_entry size (impl_client_length box) -∗ fntbl_entry box impl_box_length -∗
    shape after_override 3%nat -∗ selected_receiver p 3%nat -∗ core after_override None -∗
    WP call_ptr client p {{ v,
      ⌜size_trace limit TuplePayload (Install (Override 7)) (Returned 7) (after_override,None) ∧
        val_to_Z v ssize_t = Some 7⌝ ∗
      shape after_override 3%nat ∗ selected_receiver p 3%nat ∗ core after_override None }}.
  Proof.
    have Htrace : size_trace limit TuplePayload (Install (Override 7)) (Returned 7)
      (after_override,None).
    { exact (observed_callback_trace limit TuplePayload (Install (Override 7)) after_override
        (conj eq_refl eq_refl)). }
    iIntros "Hclient Hsize Hbox Hseq Hp Hw".
    iPoseProof (generated_box_size with "Hsize Hbox") as "Hapi".
    iPoseProof (wp_length_paired γ η selected_state selected_receiver selected_graph
      client size p _ _ _ _ _ _ (InstalledCase _ _) Htrace
      with "Hclient Hapi Hseq Hp [Hw]") as "H".
    { rewrite /selected_state. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hseq & Hp & [_ Hw])". by iFrame.
  Qed.
End Box.
