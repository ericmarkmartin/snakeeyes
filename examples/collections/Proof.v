From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Collections ContainerSize TemporarySize Mutation.
Require SnakeEyes.Runtime.SetMembership.
From SnakeEyes.Iris Require Import CollectionCall Temporary.
From SnakeEyes.CAPI Require Import Unary Nullary Reference Stack CollectionCall Collections
  ContainerSize TemporarySize Binary Status Mutation TemporaryKey.
From SnakeEyes.Examples.Collections Require Import Code.

Definition collect_client op :=
  match op with
  | Project Dict Keys => impl_client_dict_keys
  | Project Dict Values => impl_client_dict_values
  | Project Dict Items => impl_client_dict_items
  | Project Mapping Keys => impl_client_mapping_keys
  | Project Mapping Values => impl_client_mapping_values
  | Project Mapping Items => impl_client_mapping_items
  | DictCopy => impl_client_dict_copy
  | ListTuple => impl_client_list_tuple
  | SequenceList => impl_client_sequence_list
  | SequenceTuple => impl_client_sequence_tuple
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : collection_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Lemma wp_collect_client op client api p obj w :
    allowed model op w obj ->
    fntbl_entry client (collect_client op api) -∗
    collect_spec model runtime receiver owned_ref op api -∗
    receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p obj ∗
      object_post runtime owned_ref (collect_call model op obj w) v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hw".
    have Hbody : collect_client op api = impl_client_dict_keys api.
    { destruct op as [src what| | | |]; try done. destruct src, what; done. }
    rewrite Hbody. iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_set_new_client (frozen : bool) client api p input w :
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) api) -∗
    set_new_spec model runtime receiver owned_ref frozen api -∗
    live_argument receiver p input -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p input ∗
      object_post runtime owned_ref (set_call model frozen input w) v }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct frozen; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_dict_new_client client api w :
    fntbl_entry client (impl_client_dict_new api) -∗
    dict_new_spec model runtime owned_ref api -∗ runtime w None -∗
    WP Call (Val client) [] {{ object_post runtime owned_ref (dict_new_call model w) }}.
  Proof.
    iIntros "Hfn #Hapi Hw". iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_dict_clear_client client api p obj w pairs :
    entries model w obj = Some pairs ->
    fntbl_entry client (impl_client_dict_clear api) -∗
    dict_clear_spec model runtime receiver api -∗ receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ _, receiver p obj ∗ ∃ after,
      ⌜clear_dict model obj w after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hentries) "Hfn #Hapi Hp Hw".
    iApply (wp_unary with "Hfn"). iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hframe with "Harg"). iIntros "Harg".
    iDestruct (forget_pointer _ _ Hframe with "Harg") as "Harg".
    iPoseProof ("Hapi" $! p obj w pairs with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. by iFrame.
  Qed.

  Lemma wp_exact_tuple_client client api p x w :
    exact_array model TuplePayload w x = true ->
    fntbl_entry client (impl_client_sequence_tuple api) -∗
    collect_spec model runtime receiver owned_ref SequenceTuple api -∗ receiver p x -∗
    runtime w None -∗ WP call_ptr client p {{ v,
      receiver p x ∗ optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hexact) "Hfn Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_reuse_tuple with "Hapi Hp Hw").
  Qed.

  Lemma wp_exact_mapping_client what client api p x w :
    exact_dict model w x = true ->
    fntbl_entry client (collect_client (Project Mapping what) api) -∗
    collect_spec model runtime receiver owned_ref (Project Mapping what) api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      object_post runtime owned_ref (collect_call model (Project Dict what) x w) v }}.
  Proof.
    iIntros (Hexact) "Hfn Hapi Hp Hw".
    iPoseProof (wp_mapping_exact model runtime receiver owned_ref what api p x w Hexact
      with "Hapi Hp Hw") as "H". destruct what; by iApply (wp_forward_ptr with "Hfn H").
  Qed.

  Lemma wp_clear_keys_client client clear keys p x w pairs :
    entries model w x = Some pairs ->
    fntbl_entry client (impl_client_clear_keys clear keys) -∗
    dict_clear_spec model runtime receiver clear -∗
    collect_spec model runtime receiver owned_ref (Project Mapping Keys) keys -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned_ref
      (cleared (collect_call model (Project Mapping Keys)) (clear_dict model) x w) v }}.
  Proof.
    iIntros (Hentries) "Hfn Hclear Hkeys Hp Hw". iApply (wp_clear_then with "Hfn").
    by iApply (wp_clear_lookup model runtime receiver owned_ref Keys clear keys p x w pairs
      Hentries with "Hclear Hkeys Hp Hw").
  Qed.

  Variable payload_receiver : loc -> Object -> iProp Σ.
  Variable view : container_view World Object (max_int ssize_t).
  Variable release : Object -> option Exception -> World -> World -> Prop.
  Definition set_size_client (frozen : bool) :=
    if frozen then impl_client_frozen_new_size else impl_client_set_new_size.

  Lemma wp_set_new_size_client frozen client make read drop p input w :
    sized view SetEntries (set_call model frozen input) w ->
    fntbl_entry client (set_size_client frozen make read drop) -∗
    set_new_spec model runtime receiver owned_ref frozen make -∗
    container_size_spec view runtime payload_receiver SetEntries read -∗
    decref_spec runtime owned_ref release drop -∗ object_loan payload_receiver owned_ref wp_if_precond -∗
    live_argument receiver p input -∗ runtime w None -∗
    WP call_ptr client p {{
      measured_result view SetEntries runtime (live_argument receiver) release
        (set_call model frozen) p input w }}.
  Proof.
    intros Hready. rewrite set_new_spec_equiv.
    have Hbody : set_size_client frozen make read drop = measure_temporary make read drop
      by destruct frozen.
    rewrite Hbody.
    exact (wp_measured view SetEntries runtime (live_argument receiver) payload_receiver owned_ref
      release (set_call model frozen) client make read drop p input w Hready).
  Qed.

  Variable tables : table_model World Object Exception.
  Definition set_contains_client (frozen : bool) make check drop :=
    if frozen then impl_client_frozen_new_contains make check drop
    else impl_client_set_new_contains check make drop.

  Lemma wp_set_new_contains_client frozen client make check drop p q input key w :
    SetMembership.callable model tables frozen input key w ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    set_new_spec model runtime receiver owned_ref frozen make -∗
    key_spec runtime payload_receiver tables (ContainsKey SetTable) check -∗
    decref_spec runtime owned_ref release drop -∗ object_loan payload_receiver owned_ref wp_if_precond -∗
    live_argument receiver p input -∗ payload_receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{
      tested_result runtime (live_argument receiver) payload_receiver (set_call model frozen)
        (key_call tables (ContainsKey SetTable)) release bool_code p q input key w }}.
  Proof.
    intros Hready. rewrite set_new_spec_equiv key_spec_equiv.
    have Hbody : set_contains_client frozen make check drop = test_temporary_key make check drop
      by destruct frozen.
    rewrite Hbody.
    exact (wp_tested runtime (live_argument receiver) payload_receiver owned_ref payload_receiver
      (SetMembership.allowed tables) (set_call model frozen) (key_call tables (ContainsKey SetTable))
      release bool_code client make check drop p q input key w Hready).
  Qed.
End Clients.


From SnakeEyes.Runtime Require Import Remainder.
From SnakeEyes.Iris Require Import ReuseInput Remainder.
From SnakeEyes.CAPI Require Import WithTemporary.

Section Remainder.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_remaining_client client make use drop p x w :
    fntbl_entry client (impl_client_remaining_list use make drop) -∗
    collect_spec m runtime receiver owned SequenceTuple make -∗
    collect_spec m runtime receiver owned SequenceList use -∗
    decref_spec runtime owned release drop -∗ owned_test owned wp_if_precond -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned
      (remaining m release x w) v }}.
  Proof.
    rewrite !collect_spec_equiv.
    iIntros "Hfn Htuple Hlist Hdrop Htest Hp Hw".
    iPoseProof (sequence_unary m runtime receiver TuplePayload _ with "Htuple") as "Htuple".
    iPoseProof (sequence_unary m runtime receiver ListPayload _ with "Hlist") as "Hlist".
    have Hbody : impl_client_remaining_list use make drop =
      with_temporary_using OriginalInput make use drop by reflexivity.
    iEval (rewrite Hbody) in "Hfn".
    by iApply (wp_reuse_input runtime receiver owned release
      (collect_call m SequenceTuple) (collect_call m SequenceList)
      client make use drop p x w with "Hfn Htuple Hlist Hdrop Htest Hp Hw").
  Qed.
End Remainder.

From SnakeEyes.Runtime Require Import SnapshotIndex.
From SnakeEyes.CAPI Require Import Indexed Array TemporaryIndex.

Section Snapshot.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_snapshot_at_client client make get drop p x i n w :
    val_to_Z i ssize_t = Some n -> readable m x n w ->
    fntbl_entry client (impl_client_snapshot_at get make drop) -∗
    collect_spec m runtime input owned SequenceList make -∗
    array_read_spec (arrays m) runtime receiver owned live address ListStrong get -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    input p x -∗ runtime w None -∗
    WP call_index client p i {{ v, input p x ∗ object_post runtime owned
      (snapshot_at m release x n w) v }}.
  Proof.
    intros Hi Hready. rewrite collect_spec_equiv.
    iIntros "Hfn Hmake Hget Hdrop Hloan Hp Hw".
    iPoseProof (sequence_unary m runtime input ListPayload _ with "Hmake") as "Hmake".
    have Hbody : impl_client_snapshot_at get make drop = index_temporary make get drop
      by reflexivity.
    iEval (rewrite Hbody) in "Hfn".
    by iApply (wp_temporary_index (arrays m) runtime input receiver owned live address
      (collect_call m SequenceList) release client make get drop p x i n w Hi Hready
      with "Hfn Hmake Hget Hdrop Hloan Hp Hw").
  Qed.
End Snapshot.
