From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Length ContainerSize.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Length ObservedLength Examples Append AppendExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Size Mutation.
From SnakeEyes.CPython Require Import SizeDispatch BuiltinLength.
From SnakeEyes.Examples.Length Require Import Code Paired PairedDispatch.

Definition payload_kind family :=
  match family with ListPayload => ListItems | TuplePayload => TupleItems end.

Section Stored.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable denotes : loc -> nat -> iProp Σ.
  Variable p t sq : loc.
  Variable fn : addr.
  Local Notation limit := (max_int ssize_t).
  Local Notation model := (sequence_model limit 5%nat).
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation path := (ThroughSequence t sq).
  Local Notation slot := (lookup_length model).
  Local Notation api := (size_spec slot (missing_length model) (invoke_length model)).

  Definition same_handle q x :=
    (⌜q = p⌝ ∗ selected_receiver γ denotes q x)%I.

  (* The concrete ob_size field agrees with the current published
     row. The table is a separate resource. No assumption about the
     memory occupied by the list's item array is needed for length. *)
  Definition stored_state family w err :=
    (core w err ∗ route_view path p fn ∗ ⌜effective_slot w 3%nat = Some StoredLength⌝ ∗
      ∃ header items,
        ⌜payloads (storage w) !! 3%nat = Some (header,Published family items) ∧
          0 <= Z.of_nat (length items) <= limit⌝ ∗
        builtin_fields (payload_kind family) p (Z.of_nat (length items)))%I.

  Lemma stored_graph family w : stored_state family w None -∗ core w None.
  Proof. by iIntros "[$ _]". Qed.

  Lemma reads_stored family :
    reads_slot slot (stored_state family) same_handle path fn StoredLength.
  Proof.
    iIntros (q x w) "[-> [%Hptr Hp]] (Hw & Hview & %Hslot & Hsize)".
    iSplit. { iPureIntro. destruct Hptr as [-> _]. done. }
    iFrame "Hview". iIntros "Hview". by iFrame.
  Qed.

  Lemma builtin_slot helpers family :
    builtin_helpers helpers (payload_kind family) -∗
    fntbl_entry (fn_loc fn) (builtin_body helpers (payload_kind family)) -∗
    selected_spec (stored_state family) same_handle slot (Some StoredLength)
      (invoke_length model StoredLength) (size_binding (fn_loc fn)).
  Proof.
    iIntros "#Hhelpers #Hfn !>" (q x w _) "[-> [%Hptr Hp]] (Hw & Hview & %Hslot & Hfields)".
    destruct Hptr as [-> Hnz].
    iDestruct "Hfields" as (header items [Hrow Hbound]) "Hn".
    iPoseProof (read_builtin_length _ _ _ p (Z.of_nat (length items))
      with "Hhelpers Hfn") as "#Hread".
    iApply ("Hread" with "Hn"). iIntros (v Hv) "Hn".
    iExists (checked_length limit 5%nat (length items)).
    iSplit.
    { iPureIntro. rewrite /size_encoding /checked_length. destruct (decide _); [done|contradiction]. }
    iExists w. iSplit.
    { iPureIntro. split; last done. simpl. by rewrite Hrow. }
    rewrite /checked_length. destruct (decide _); last contradiction.
    rewrite /same_handle /selected_receiver /stored_state. iFrame "Hp Hw Hview".
    iSplit; first done. iSplit; first done. iExists header, items. by iFrame.
  Qed.

  Lemma cpython_stored_size env size helpers family :
    route_code path env size -∗
    builtin_helpers helpers (payload_kind family) -∗
    fntbl_entry (fn_loc fn) (builtin_body helpers (payload_kind family)) -∗
    api (stored_state family) same_handle size.
  Proof.
    iIntros "Hroute Hhelpers Hfn".
    iApply (routed_size_spec _ _ _ _ _ _ _ _ _ _ (reads_stored family) with "Hroute").
    by iApply (builtin_slot with "Hhelpers Hfn").
  Qed.

  Local Notation seq family items :=
    (sequence_type γ η receiver_header family items (Some StoredLength)).

  Definition stored_view family items w err :=
    (seq family items w 3%nat ∗ core w err ∗ route_view path p fn ∗
      builtin_fields (payload_kind family) p (Z.of_nat (length items)))%I.

  Local Lemma published_row family items w err :
    core w err -∗ published γ η 3%nat 1 receiver_header family items -∗
    ⌜consistent (storage w) ∧
      payloads (storage w) !! 3%nat = Some (receiver_header,Published family items)⌝.
  Proof.
    iIntros "Hw Hpub". iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow. iDestruct "Hs" as "[%Hok _]". done.
  Qed.

  Lemma stored_view_equiv family items w err :
    0 <= Z.of_nat (length items) <= limit ->
    stored_view family items w err ⊣⊢ seq family items w 3%nat ∗ stored_state family w err.
  Proof.
    intros Hbound. iSplit.
    - iIntros "([Hpub %Hslot] & Hw & Hview & Hsize)".
      iDestruct (published_row with "Hw Hpub") as %[Hok Hrow].
      destruct (class_from_payload _ _ _ _ _ Hok Hrow) as (d & Hd & Hclass).
      rewrite /stored_state. iSplitL "Hpub"; first by iFrame.
      iFrame "Hw Hview". iSplit.
      + iPureIntro. by rewrite /effective_slot Hd Hclass.
      + iExists receiver_header, items. by iFrame.
    - iIntros "([Hpub %Hslot] & Hw & Hview & _ & Hfields)".
      iDestruct "Hfields" as (h ys [Hrow _]) "Hsize".
      iDestruct (published_row with "Hw Hpub") as %[_ Hy].
      rewrite Hy in Hrow. injection Hrow as <- <-. rewrite /stored_view. by iFrame.
  Qed.

  (* Known published tuples and lists can now be measured without
     assuming either a size API contract or a contract for its slot. *)
  Theorem wp_pair_cpython_stored client size env helpers family :
    fntbl_entry client (impl_client_length size) -∗ route_code path env size -∗
    builtin_helpers helpers (payload_kind family) -∗
    fntbl_entry (fn_loc fn) (builtin_body helpers (payload_kind family)) -∗
    selected_receiver γ denotes p 3%nat -∗
    stored_view family receiver_items (initial_state family) None -∗
    WP call_ptr client p {{ v,
      ⌜size_trace limit family Keep (Returned 2) (initial_state family,None) ∧
        val_to_Z v ssize_t = Some 2⌝ ∗ selected_receiver γ denotes p 3%nat ∗
      stored_view family receiver_items (initial_state family) None }}.
  Proof.
    have Htrace : size_trace limit family Keep (Returned 2) (initial_state family,None).
    { destruct family; exact (observed_callback_trace limit _ Keep _ (conj eq_refl eq_refl)). }
    iIntros "Hclient Hroute Hhelpers Hfn Hp Hview".
    iEval (rewrite stored_view_equiv; last done) in "Hview".
    iDestruct "Hview" as "[Hseq Hw]".
    iPoseProof (cpython_stored_size env size helpers family with "Hroute Hhelpers Hfn") as "Hapi".
    iPoseProof (wp_length_paired γ η (stored_state family) same_handle (stored_graph family)
      client size p _ _ _ _ _ _ (UnchangedCase _) Htrace
      with "Hclient Hapi Hseq [Hp] Hw") as "H".
    { by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hseq & [_ Hp] & Hw)".
    rewrite stored_view_equiv; last done. by iFrame.
  Qed.

  Local Notation list_state := (stored_state ListPayload).
  Local Notation list_start := (initial_state ListPayload).
  Local Notation list_view := (stored_view ListPayload).

  Definition observed_after_append (v : val) :=
    (∃ out after,
      ⌜size_trace limit ListPayload TryAppendSelf out (after,pending_error out) ∧
        append_result out (after,pending_error out) ∧ val_to_Z v ssize_t = Some (abi_length out)⌝ ∗
      selected_receiver γ denotes p 3%nat ∗ selected_receiver γ denotes p 3%nat ∗
      list_view (match out with Returned _ => [4%nat;4%nat;3%nat] | Raised _ => receiver_items end)
        after (pending_error out))%I.

  (* The append implementation must restore the concrete field and the
     graph at its successor. Only a successful append reaches the
     generated size dispatcher and built-in list slot. *)
  Theorem wp_pair_cpython_append client append size env helpers :
    fntbl_entry client (impl_client_append_length append size) -∗
    append_spec (with_list γ η list_state 3%nat) same_handle (append_arrays 5%nat) append -∗
    route_code path env size -∗ builtin_helpers helpers ListItems -∗
    fntbl_entry (fn_loc fn) (builtin_body helpers ListItems) -∗
    selected_receiver γ denotes p 3%nat -∗ selected_receiver γ denotes p 3%nat -∗
    list_view receiver_items list_start None -∗
    WP call_ptr client p {{ observed_after_append }}.
  Proof.
    iIntros "Hclient Happ Hroute Hhelpers Hfn Hp Hq Hview".
    iEval (rewrite stored_view_equiv; last done) in "Hview".
    iDestruct "Hview" as "[Hseq Hw]".
    iPoseProof (cpython_stored_size env size helpers ListPayload with "Hroute Hhelpers Hfn") as "Hapi".
    iPoseProof (wp_pair_try_append γ η list_state same_handle (stored_graph ListPayload)
      client append size p with "Hclient Happ Hapi Hseq [Hp] [Hq] Hw") as "H"; try by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after Hresult) "(Hseq & [_ Hp] & [_ Hq] & Hw)".
    iExists out, after. iFrame "Hp Hq". iSplit; first done.
    rewrite stored_view_equiv; [by iFrame|by destruct out].
  Qed.
End Stored.
