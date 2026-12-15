From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Operators Indexed Sequence Slices.
Require SnakeEyes.Iris.Slices.
From SnakeEyes.CAPI Require Import Status Binary Indexed Ternary CString Reference Forward Sequence Slices.
From SnakeEyes.Examples.Sequence Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition bounds_args : list parameter :=
  [("obj", PtrOp); ("start", IntOp ssize_t); ("stop", IntOp ssize_t)].
Definition write_args := bounds_args ++ [("value", PtrOp)].

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable ops : sequence_ops W O E.
  Variable model : slice_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_concat_client how client api p q x y w :
    fntbl_entry client (match how with Ordinary => impl_client_concat api
                                    | InPlace => impl_client_iconcat api end) -∗
    concat_spec ops runtime receiver owned_ref how api -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver q y ∗
      sequence_result runtime receiver owned_ref p x (combine_sequence ops how x (ConcatWith y) w) v }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hq Hw".
    destruct how; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_repeat_client how client api p i n x w :
    val_to_Z i ssize_t = Some n ->
    fntbl_entry client (match how with Ordinary => impl_client_repeat api
                                    | InPlace => impl_client_irepeat api end) -∗
    SnakeEyes.CAPI.Sequence.repeat_spec ops runtime receiver owned_ref how api -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i
      {{ sequence_result runtime receiver owned_ref p x (combine_sequence ops how x (RepeatBy n) w) }}.
  Proof.
    iIntros (Hi) "Hfn #Hapi Hp Hw".
    destruct how; iApply (wp_forward_index _ _ _ _ n with "Hfn"); try done;
      iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Lemma wp_fast_client client api p q x msg w :
    fntbl_entry client (impl_client_fast api) -∗ fast_spec ops runtime receiver owned_ref api -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗ WP call_pair client p q
      {{ v, cstring q msg ∗ sequence_result runtime receiver owned_ref p x (fast ops x msg w) v }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_slice_new_client client api p q r start stop step w :
    fntbl_entry client (impl_client_slice_new api) -∗ slice_new_spec model runtime receiver owned_ref api -∗
    live_argument receiver p start -∗ live_argument receiver q stop -∗ live_argument receiver r step -∗
    runtime w None -∗ WP call_three client p (val_of_loc q) r
      {{ slice_new_post model runtime receiver owned_ref p q r start stop step w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hq Hr Hw". iApply (wp_forward_three client api PtrOp with "Hfn");
      [apply val_of_loc_n_length | apply mem_cast_id_loc |].
    iApply ("Hapi" with "Hp Hq Hr Hw").
  Qed.

  Definition get_client kind :=
    match kind with
    | MappingSlice => impl_client_sequence_slice
    | PayloadSlice ListPayload => impl_client_list_slice
    | PayloadSlice TuplePayload => impl_client_tuple_slice
    end.

  Lemma wp_slice_get_client kind client api p i j x start stop w :
    val_to_Z i ssize_t = Some start -> val_to_Z j ssize_t = Some stop -> allowed model kind w x ->
    fntbl_entry client (get_client kind api) -∗ slice_get_spec model runtime receiver owned_ref kind api -∗
    receiver p x -∗ runtime w None -∗ WP Call (Val client) (Val <$> slice_args p i j)
      {{ sequence_result runtime receiver owned_ref p x (slice_get model kind x start stop w) }}.
  Proof.
    iIntros (Hi Hj Hkind) "Hfn #Hapi Hp Hw".
    have Hbody : get_client kind api = forwarder bounds_args api by destruct kind as [|[]]; done.
    rewrite Hbody. iApply (wp_forward bounds_args client api (slice_args p i j) with "Hfn").
    - check_forwarder.
    - check_arguments.
    - iApply ("Hapi" $! p i j x start stop w with "[] [] [] Hp Hw"); done.
  Qed.

  Lemma wp_slice_del_client client api p i j x start stop w :
    val_to_Z i ssize_t = Some start -> val_to_Z j ssize_t = Some stop ->
    fntbl_entry client (impl_client_delete_slice api) -∗ slice_del_spec model runtime receiver api -∗
    receiver p x -∗ runtime w None -∗ WP Call (Val client) (Val <$> slice_args p i j)
      {{ splice_post model runtime receiver false p x start stop None w }}.
  Proof.
    iIntros (Hi Hj) "Hfn #Hapi Hp Hw".
    iApply (wp_forward bounds_args client api (slice_args p i j) with "Hfn").
    - check_forwarder.
    - check_arguments.
    - iApply ("Hapi" $! p i j x start stop w with "[] [] Hp Hw"); done.
  Qed.

  Lemma wp_slice_set_client (concrete : bool) client api p i j q x start stop input w :
    val_to_Z i ssize_t = Some start -> val_to_Z j ssize_t = Some stop ->
    (concrete = true -> typed model ListPayload w x) ->
    fntbl_entry client ((if concrete then impl_client_list_set_slice else impl_client_set_slice) api) -∗
    slice_set_spec model runtime receiver concrete api -∗
    receiver p x -∗ live_argument receiver q input -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_set_args p i j q)
      {{ v, live_argument receiver q input ∗ splice_post model runtime receiver concrete p x start stop input w v }}.
  Proof.
    iIntros (Hi Hj Hkind) "Hfn #Hapi Hp Hq Hw".
    have Hbody : (if concrete then impl_client_list_set_slice else impl_client_set_slice) api =
                 forwarder write_args api by destruct concrete; done.
    rewrite Hbody. iApply (wp_forward write_args client api (slice_set_args p i j q) with "Hfn").
    - check_forwarder.
    - check_arguments.
    - iApply ("Hapi" $! p i j q x start stop input w with "[] [] [] Hp Hq Hw"); done.
  Qed.

  Lemma wp_fast_exact_client client api p q x msg w :
    fast_input ops w x = true ->
    fntbl_entry client (impl_client_fast api) -∗ fast_spec ops runtime receiver owned_ref api -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, cstring q msg ∗ receiver p x ∗
      optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hexact) "Hfn Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    by iApply (wp_fast_exact with "Hapi Hp Hq Hw").
  Qed.

  Lemma wp_whole_tuple_client client api p i j x start stop w xs :
    val_to_Z i ssize_t = Some start -> val_to_Z j ssize_t = Some stop ->
    contents (arrays model) TuplePayload w x = Some xs -> exact_tuple model w x = true ->
    start <= 0 -> Z.of_nat (length xs) <= stop ->
    fntbl_entry client (impl_client_tuple_slice api) -∗
    slice_get_spec model runtime receiver owned_ref (PayloadSlice TuplePayload) api -∗
    receiver p x -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_args p i j)
      {{ v, receiver p x ∗ optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hj Hxs Hexact Hlo Hhi) "Hfn Hapi Hp Hw".
    iApply (wp_forward bounds_args client api (slice_args p i j) with "Hfn");
      [check_forwarder|check_arguments|].
    by iApply (wp_whole_tuple model runtime receiver owned_ref api p i j x start stop w xs
      Hi Hj Hxs Hexact Hlo Hhi with "Hapi Hp Hw").
  Qed.

  Lemma wp_splice_client client api p i j q x start stop y w :
    val_to_Z i ssize_t = Some start -> val_to_Z j ssize_t = Some stop ->
    typed model ListPayload w x ->
    fntbl_entry client (impl_client_list_set_slice api) -∗
    slice_set_spec model runtime receiver true api -∗ receiver p x -∗
    live_argument receiver q y -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_set_args p i j q)
      {{ v, (live_argument receiver q y ∗ receiver p x) ∗
        status_post runtime (Iris.Slices.splice_result model x start stop y w) v }}.
  Proof.
    iIntros (Hi Hj Hlist) "Hfn Hapi Hp Hq Hw".
    iApply (wp_forward write_args client api (slice_set_args p i j q) with "Hfn");
      [check_forwarder|check_arguments|].
    by iApply (wp_splice with "Hapi Hp Hq Hw").
  Qed.
End Clients.


From SnakeEyes.Runtime Require Import Result Effects KeyedTemporary.
From SnakeEyes.Iris Require Import Temporary.
Require SnakeEyes.Iris.Sequence.
From SnakeEyes.CAPI Require Import ObjectCall KeyedTemporary.

Section Repeated.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable ops : sequence_ops W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_fast_twice_client client api drop p q x msg w :
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fast_spec ops runtime receiver owned api -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ cstring q msg ∗
      object_post runtime owned (twice ops release x msg w) v }}.
  Proof.
    iIntros "Hfn Hapi Hdrop Hloan Hp Hq Hw".
    iEval (rewrite fast_spec_equiv) in "Hapi". iDestruct "Hapi" as "#Hapi".
    have Hbody : impl_client_fast_twice api drop = with_keyed_temporary api api drop
      by reflexivity.
    iEval (rewrite Hbody) in "Hfn".
    iApply (wp_keyed_temporary runtime receiver receiver owned cstring
      Iris.Sequence.any Iris.Sequence.any (fast ops) (fast ops) release
      client api api drop p q x msg w I ltac:(by intros)
      with "Hfn Hapi Hapi Hdrop Hloan Hp Hq Hw").
  Qed.
End Repeated.
