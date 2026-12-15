From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples Append
  MethodEffect MethodAppend MethodExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Size Mutation Binding Status Keyed.
From SnakeEyes.CPython Require Import SizeDispatch.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch.

Local Notation limit := (max_int ssize_t).
Local Notation primitive := (sequence_model limit 5%nat).
Local Notation table := (replace_override 7 TryAppendSelf 7).
Local Notation active := (effectful_methods primitive 5%nat table).
Local Notation world := (sequence_state nat).
Local Notation tag := (Override 7).
Local Notation checked := (method_result limit 5%nat 7).
Local Notation invoke := (invoke_length active).
Local Notation lookup := (lookup_length active).
Local Notation missing := (missing_length active).

(* The caller enters the generated C size wrapper with the override
   already installed. The named client performs that installation
   before its final instruction. *)
Definition matching_method (out : outcome nat) after :=
  method_client_run limit 7 out after ∧
  ((out = Returned 7 ∧ after = after_method ∧
    method_trace primitive TryAppendSelf 7 3%nat before_method (Returned 7) after 2) ∨
   (out = Raised 5%nat ∧ after = before_method ∧
    method_trace primitive TryAppendSelf 7 3%nat before_method (Raised 5%nat) after 1)).

Definition method_items (out : outcome nat) :=
  match out with Returned _ => [4%nat;4%nat;3%nat] | Raised _ => receiver_items end.

Lemma method_match out after :
  size_action active 3%nat before_method out after ->
  matching_method (length_result out) after ∧
  payloads (storage after) !! 3%nat =
    Some (receiver_header,Published ListPayload (method_items (length_result out))).
Proof.
  intros Hsize. apply (method_dispatch primitive 5%nat table tag TryAppendSelf 7 3%nat
    before_method _ _ eq_refl eq_refl) in Hsize as (r & Hact & ->).
  have Hclient := run_append_method limit 7 _ _ Hact.
  have Hmethod := method_execution primitive TryAppendSelf 7 3%nat before_method _ _ Hact.
  destruct Hact as (h & xs & Hrow & cases).
  have Hstart : payloads (storage before_method) !! 3%nat =
      Some (receiver_header,Published ListPayload receiver_items) by done.
  rewrite Hstart in Hrow. injection Hrow as <- <-.
  destruct cases as [[-> ->]|[-> ->]]; split; try done; (split; first done).
  - left. by repeat split.
  - right. by repeat split.
Qed.

Section Method.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable denotes : loc -> nat -> iProp Σ.
  Variable runtime : world -> option nat -> iProp Σ.
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation receiver := (selected_receiver γ denotes).
  Local Notation seq items w := (sequence_type γ η receiver_header ListPayload items (Some tag) w 3%nat).
  Variable path : size_route.
  Variable fn : addr.
  Variable p : loc.

  Hypothesis expose_graph : ∀ w err, runtime w err -∗ core w err.

  (* The append contract receives the method table and ob_type back
     from the dispatcher. It can read these fields while appending. *)
  Definition routed_state w err := (route_view path p fn ∗ runtime w err)%I.
  Definition routed_handle q x := (⌜q = p⌝ ∗ receiver q x)%I.

  Lemma routed_graph w err : routed_state w err -∗ core w err.
  Proof. iIntros "[_ Hw]". by iApply expose_graph. Qed.

  Local Notation append_api :=
    (append_spec (with_list γ η routed_state 3%nat) routed_handle (append_arrays 5%nat)).

  Definition measured_state w err := (routed_state w err ∗ ∃ items, seq items w)%I.

  Lemma measured_graph w err :
    measured_state w err -∗ append_method_state 5%nat γ η 3%nat receiver_header 7 w err.
  Proof. iIntros "[Hw $]". by iApply routed_graph. Qed.

  (* There are two handle permissions for the same receiver, one
     for each append argument. The payload is lent just once. *)
  Definition append_handle q x := (routed_handle q x ∗ routed_handle q x)%I.

  Lemma reads_append :
    reads_slot lookup measured_state append_handle path fn tag.
  Proof.
    iIntros (q x w) "[[-> Hp] Hq] Hw".
    iAssert ⌜lookup w x = Some tag⌝%I as %Hslot.
    { iDestruct "Hp" as "[[%Heq _] _]". subst x.
      iDestruct (measured_graph with "Hw") as "[Hr Hseq]".
      iDestruct "Hseq" as (items) "[Hseq %Hknown]".
      iDestruct (observe_sequence with "Hr Hseq") as %[Hok Hrow].
      destruct (class_from_payload _ _ _ _ _ Hok Hrow) as (d & Hd & Hclass).
      iPureIntro. change (effective_slot w 3%nat = Some tag).
      by rewrite /effective_slot Hd Hclass. }
    iDestruct "Hw" as "([Hview Hw] & Hseq)".
    iFrame "Hview". iSplit; first done. iIntros "Hview". by iFrame.
  Qed.

  Lemma append_slot append :
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_api append -∗
    selected_spec measured_state append_handle lookup (Some tag)
      (invoke tag) (size_binding (fn_loc fn)).
  Proof.
    rewrite append_spec_equiv. iIntros "#Hslot #Hapi !>" (q x w _) "[Hp Hq] [Hw Hseq]".
    iAssert ⌜x = 3%nat⌝%I as %->. { by iDestruct "Hp" as "[_ [[%Hx _] _]]". }
    iDestruct "Hseq" as (items) "Hseq".
    iApply (wp_client_append_box_length with "Hslot").
    iPoseProof (run_self_append 5%nat γ η routed_state routed_handle (int_binding status_code (key_expr append))
      q 3%nat w receiver_header items (Some tag) (λ before, routed_graph before None)
      with "Hapi Hseq Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv after Hact) "(Hseq & Hp & Hq & Hw)".
    have Hinvoke : invoke tag 3%nat w (checked r) after.
    { change (invoke_method primitive 5%nat TryAppendSelf 7 3%nat w (checked r) after).
      apply invoke_method_exact. by exists r. }
    destruct r as [[]|e]; [iLeft|iRight]; (iSplit; first done).
    - iExists (checked (Returned tt)). iSplit; first done. iExists after. iSplit; first done.
      iFrame "Hp Hq Hw". iExists _. done.
    - iExists (checked (Raised e)). iSplit; first done. iExists after. iSplit; first done.
      iFrame "Hp Hq Hw". iExists _. done.
  Qed.

  Theorem routed_append_size env size append :
    route_code path env size -∗ fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_api append -∗
    size_spec lookup missing invoke measured_state append_handle size.
  Proof.
    iIntros "Hroute Hslot Hapi".
    iApply (routed_size_spec _ _ _ _ _ path env size fn tag reads_append
      with "Hroute"). by iApply (append_slot with "Hslot Hapi").
  Qed.

  (* Every completed call via the CPython dispatcher and generated
     slot has a matching method trace and caller trace. The same
     mutable permission describes the new row on both exits. *)
  Theorem wp_paired_method client size env append :
    fntbl_entry client (impl_client_length size) -∗
    route_code path env size -∗ fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_api append -∗ route_view path p fn -∗
    seq receiver_items before_method -∗ receiver p 3%nat -∗ receiver p 3%nat -∗
    runtime before_method None -∗
    WP call_ptr client p {{ v, ∃ out after,
      ⌜matching_method out after ∧ val_to_Z v ssize_t = Some (abi_length out)⌝ ∗
      route_view path p fn ∗ seq (method_items out) after ∗
      receiver p 3%nat ∗ receiver p 3%nat ∗ runtime after (pending_error out) }}.
  Proof.
    iIntros "Hclient Hroute Hslot Hapi Hview Hseq Hp Hq Hw".
    iPoseProof (routed_append_size env size append with "Hroute Hslot Hapi") as "Hsize".
    iEval (rewrite size_spec_equiv) in "Hsize".
    iApply (wp_client_length with "Hclient").
    iPoseProof ("Hsize" $! p 3%nat before_method with "[Hp Hq] [Hview Hw Hseq]") as "H".
    { by iFrame. }
    { iFrame "Hview Hw". iExists receiver_items. done. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv after Hact) "([[_ Hp] [_ Hq]] & [Hview Hw] & Hseq)".
    destruct (method_match _ _ Hact) as [Hmatch Hrow].
    iDestruct "Hseq" as (items) "[Hseq %Hknown]".
    iAssert ⌜items = method_items (length_result out)⌝%I as %->.
    { iPoseProof (expose_graph with "Hw") as "Hg".
      iEval (rewrite state_store) in "Hg". iDestruct "Hg" as (rs) "[Hs _]".
      iDestruct (payload_lookup with "Hs Hseq") as %Hactual.
      iPureIntro. rewrite Hrow in Hactual. by injection Hactual. }
    iExists (length_result out), after. iFrame "Hp Hq Hview Hseq".
    destruct out; by iFrame.
  Qed.
End Method.
