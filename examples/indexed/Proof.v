From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Indexed SequenceIndex.
From SnakeEyes.CAPI Require Import Indexed Ternary Stack Reference Status Array Sequence.
From SnakeEyes.Examples.Indexed Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable live : World -> Object -> Prop.
  Variable address : World -> Object -> loc.
  Variable model : array_model World Object Exception.

  Definition read_client access :=
    match access with
    | ListBorrow => impl_client_list_get
    | ListStrong => impl_client_list_ref
    | TupleBorrow => impl_client_tuple_get
    end.

  Lemma wp_read_client access client api p i n o w items :
    val_to_Z i ssize_t = Some n -> contents model (family access) w o = Some items ->
    fntbl_entry client (read_client access api) -∗
    array_read_spec model runtime receiver owned_ref live address access api -∗
    receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ array_read_post model runtime receiver owned_ref live address access p items o w n }}.
  Proof.
    iIntros (Hi Hitems) "Hfn #Hapi Hp Hw".
    destruct access; iApply (wp_forward_index _ _ _ _ n with "Hfn"); try done;
      iApply ("Hapi" $! p i items o w n with "[] [] Hp Hw"); done.
  Qed.

  Lemma wp_read_hit_client access client api p i n o w items y :
    val_to_Z i ssize_t = Some n -> contents model (family access) w o = Some items ->
    at_index items n = Some y -> fntbl_entry client (read_client access api) -∗
    array_read_spec model runtime receiver owned_ref live address access api -∗
    receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p o ∗ ⌜borrowed live address w (Some y) v⌝ ∗
      (if access is ListStrong then optional_ref owned_ref (Some y) v else emp) ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hitems Hhit) "Hfn Hapi Hp Hw".
    iPoseProof (wp_read_hit model runtime receiver owned_ref live address access api p i items o w n y
      Hi Hitems Hhit with "Hapi Hp Hw") as "H".
    destruct access; by iApply (wp_forward_index _ _ _ _ n with "Hfn H").
  Qed.

  Lemma wp_tuple_ref_client client get retain p i n o w items :
    val_to_Z i ssize_t = Some n -> contents model TuplePayload w o = Some items ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    array_read_spec model runtime receiver owned_ref live address TupleBorrow get -∗
    xnewref_spec runtime owned_ref live address retain -∗
    receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p o ∗ ∃ out after,
      ⌜array_read model items w n out after⌝ ∗ new_ref_result runtime owned_ref out after v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Hget Hretain Hp Hw".
    iPoseProof (wp_tuple_promote model runtime receiver owned_ref live address get retain
      p i items o w n Hi Hitems with "Hget Hretain Hp Hw") as "H".
    iApply (wp_indexed ssize_t _ _ _ n with "Hfn"); first done.
    iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "H"). iIntros (ptr) "H".
    iApply (wp_wand with "H"). iIntros (v) "Hv". iApply wps_return.
    iFrame "Ha Hv". iExists i. iFrame. iPureIntro. split; [exact (val_to_Z_length _ _ _ Hi)|done].
  Qed.

  (* This client accepts a borrowed live value. It acquires the reference
     consumed by SetItem, including when the index is out of range. *)
  Lemma wp_list_set_client client api inc p i n q o value w items :
    val_to_Z i ssize_t = Some n -> contents model ListPayload w o = Some items ->
    fntbl_entry client (impl_client_list_set api inc) -∗
    incref_spec runtime receiver owned_ref inc -∗ list_set_spec model runtime receiver owned_ref api -∗
    receiver p o -∗ live_argument receiver q (Some value) -∗ runtime w None -∗
    WP call_three client p i q {{ v, live_argument receiver q (Some value) ∗
      list_write_post runtime receiver (list_replace model o items w n value) p o v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Hinc Hset Hp Hq Hw".
    iPoseProof (wp_retain_set model runtime receiver owned_ref inc api p i q items o value w n
      Hi Hitems with "Hinc Hset Hp Hq Hw") as "H".
    have Hv := val_to_Z_length _ _ _ Hi.
    iApply (wp_three client (IntOp ssize_t) with "Hfn"); first exact Hv.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "H"). iIntros (ignored) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply (wps_return_three api (IntOp ssize_t) with "Ha Hb Hc H");
      [exact Hv|exact (mem_cast_id_int _ _ _ Hi)|done|done|done].
  Qed.

  Lemma wp_list_insert_client client api p i n q o value w items :
    val_to_Z i ssize_t = Some n -> contents model ListPayload w o = Some items ->
    fntbl_entry client (impl_client_list_insert api) -∗ list_insert_spec model runtime receiver api -∗
    receiver p o -∗ receiver q value -∗ runtime w None -∗
    WP call_three client p i q {{ v, receiver q value ∗
      list_write_post runtime receiver (array_insert model o items w n value) p o v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn #Hapi Hp Hq Hw".
    iApply (wp_forward_three client api (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi) | exact (mem_cast_id_int _ _ _ Hi) |].
    iApply ("Hapi" $! p i q items o value w n with "[] [] Hp Hq Hw"); done.
  Qed.

  Variable seq : sequence_model World Object Exception (max_int ssize_t).

  Lemma wp_sequence_get_client client api p i n o w :
    val_to_Z i ssize_t = Some n ->
    fntbl_entry client (impl_client_sequence_get api) -∗
    sequence_get_spec seq runtime receiver owned_ref api -∗ receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ sequence_read_post seq runtime receiver owned_ref p o w n }}.
  Proof.
    iIntros (Hi) "Hfn #Hapi Hp Hw". iApply (wp_forward_index _ _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" $! p i o w n with "[] Hp Hw"). done.
  Qed.

  Lemma wp_sequence_delete_client client api p i n o w :
    val_to_Z i ssize_t = Some n ->
    fntbl_entry client (impl_client_sequence_delete api) -∗
    sequence_delete_spec seq runtime receiver api -∗ receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ sequence_write_post seq runtime receiver None p o w n }}.
  Proof.
    iIntros (Hi) "Hfn #Hapi Hp Hw". iApply (wp_forward_index _ _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" $! p i o w n with "[] Hp Hw"). done.
  Qed.

  Lemma wp_sequence_set_client client api p i n q o value w :
    val_to_Z i ssize_t = Some n ->
    fntbl_entry client (impl_client_sequence_set api) -∗ sequence_set_spec seq runtime receiver api -∗
    receiver p o -∗ receiver q value -∗ runtime w None -∗
    WP call_three client p i q {{ v, receiver q value ∗
      sequence_write_post seq runtime receiver (Some value) p o w n v }}.
  Proof.
    iIntros (Hi) "Hfn #Hapi Hp Hq Hw".
    iApply (wp_forward_three client api (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi) | exact (mem_cast_id_int _ _ _ Hi) |].
    iApply ("Hapi" $! p i q o value w n with "[] Hp Hq Hw"). done.
  Qed.

  (* One length callback, even if adding its result leaves a negative index.
     A failed callback bypasses the item slot entirely. *)
  Lemma wp_adjusted_get_client client api p i n x w result mid :
    val_to_Z i ssize_t = Some n -> n < 0 ->
    has_action seq Runtime.Indexed.Fetch w x = true -> has_seq_length seq w x = true ->
    (∀ out after, Runtime.Indexed.seq_length seq x w out after -> out = result ∧ after = mid) ->
    fntbl_entry client (impl_client_sequence_get api) -∗
    sequence_get_spec seq runtime receiver owned_ref api -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗
      object_post runtime owned_ref (dispatch x (read_item seq) (adjusted n result) mid) v }}.
  Proof.
    iIntros (Hi Hn Hslot Hlen Hresult) "Hfn Hapi Hp Hw".
    iApply (wp_forward_index _ _ _ _ n with "Hfn"); first done.
    iApply (wp_get_known seq runtime receiver owned_ref api p i x w n (adjusted n result)
      mid Hi Hslot with "Hapi Hp Hw"). by apply known_length.
  Qed.

  Lemma wp_adjusted_set_client client api p i n q x y w len mid :
    val_to_Z i ssize_t = Some n -> n < 0 ->
    has_action seq Runtime.Indexed.Assign w x = true -> has_seq_length seq w x = true ->
    (∀ out after, Runtime.Indexed.seq_length seq x w out after -> out = Returned len ∧ after = mid) ->
    fntbl_entry client (impl_client_sequence_set api) -∗ sequence_set_spec seq runtime receiver api -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_three client p i q {{ v, (receiver q y ∗ receiver p x) ∗
      status_post runtime (write_item seq (Some y) x (n + length_Z len) mid) v }}.
  Proof.
    iIntros (Hi Hn Hslot Hlen Hresult) "Hfn Hapi Hp Hq Hw".
    iApply (wp_forward_three client api (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi)|exact (mem_cast_id_int _ _ _ Hi)|].
    iApply (wp_set_known seq runtime receiver api p i q x y w n (Returned (n + length_Z len))
      mid Hi Hslot with "Hapi Hp Hq Hw").
    exact (known_length seq x w n (Returned len) mid Hn Hlen Hresult).
  Qed.

  Lemma wp_direct_delete_client client api p i n x w :
    val_to_Z i ssize_t = Some n -> (0 <= n ∨ has_seq_length seq w x = false) ->
    has_action seq Runtime.Indexed.Delete w x = true ->
    fntbl_entry client (impl_client_sequence_delete api) -∗
    sequence_delete_spec seq runtime receiver api -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗
      status_post runtime (write_item seq None x n w) v }}.
  Proof.
    iIntros (Hi Hdirect Hslot) "Hfn Hapi Hp Hw".
    iApply (wp_forward_index _ _ _ _ n with "Hfn"); first done.
    iApply (wp_delete_known seq runtime receiver api p i x w n (Returned n)
      w Hi Hslot with "Hapi Hp Hw"). by apply direct.
  Qed.
End Clients.

From SnakeEyes.Runtime Require Import ListExchange.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import ListExchange.

Section Exchange.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Local Notation get_spec := (array_read_spec model runtime receiver owned live address ListStrong).
  Local Notation inc_spec := (incref_spec runtime receiver owned).
  Local Notation set_spec := (list_set_spec model runtime receiver owned).

  Lemma wp_list_exchange_client client get inc set drop p i q x xs n y w :
    val_to_Z i ssize_t = Some n -> contents model ListPayload w x = Some xs ->
    fntbl_entry client (impl_client_list_exchange get set drop inc) -∗
    get_spec get -∗ inc_spec inc -∗ set_spec set -∗ owned_test owned wp_if_precond -∗
    receiver p x -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_three client p i q {{ v, live_argument receiver q (Some y) ∗ receiver p x ∗
      object_post runtime owned (exchange model x xs n y w) v }}.
  Proof.
    have Hbody : impl_client_list_exchange get set drop inc = exchange_body get inc set drop
      by reflexivity.
    rewrite Hbody.
    exact (wp_exchange model runtime receiver owned live address client get inc set drop
      p i q x xs n y w).
  Qed.

  Lemma wp_list_exchange_hit client get inc set drop p i q x xs n old y w :
    val_to_Z i ssize_t = Some n -> contents model ListPayload w x = Some xs ->
    at_index xs n = Some old ->
    fntbl_entry client (impl_client_list_exchange get set drop inc) -∗
    get_spec get -∗ inc_spec inc -∗ set_spec set -∗ owned_test owned wp_if_precond -∗
    receiver p x -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_three client p i q {{ v, live_argument receiver q (Some y) ∗ receiver p x ∗
      optional_ref owned (Some old) v ∗ ∃ mid after,
        ⌜committed model x w (replace_at xs n y) mid ∧ release_item model old mid after⌝ ∗
        runtime after None }}.
  Proof.
    iIntros (Hi Hxs Hhit) "Hfn Hget Hinc Hset Htest Hp Hq Hw".
    iPoseProof (wp_list_exchange_client client get inc set drop p i q x xs n y w
      Hi Hxs with "Hfn Hget Hinc Hset Htest Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as ([z|e] after Hout) "H".
    - destruct Hout as [Hz (mid & Hcommit & Hrelease)].
      rewrite Hhit in Hz. injection Hz as <-. iDestruct "H" as "[$ Hw]".
      iExists mid,after. by iFrame.
    - destruct Hout as [Hz _]. congruence.
  Qed.

  Lemma wp_list_exchange_miss client get inc set drop p i q x xs n y w :
    val_to_Z i ssize_t = Some n -> contents model ListPayload w x = Some xs ->
    at_index xs n = None ->
    fntbl_entry client (impl_client_list_exchange get set drop inc) -∗
    get_spec get -∗ inc_spec inc -∗ set_spec set -∗ owned_test owned wp_if_precond -∗
    receiver p x -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_three client p i q {{ v, live_argument receiver q (Some y) ∗ receiver p x ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ e after,
        ⌜index_failure model OutOfBounds w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hxs Hmiss) "Hfn Hget Hinc Hset Htest Hp Hq Hw".
    iPoseProof (wp_list_exchange_client client get inc set drop p i q x xs n y w
      Hi Hxs with "Hfn Hget Hinc Hset Htest Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as ([z|e] after Hout) "H".
    - destruct Hout as [Hz _]. congruence.
    - destruct Hout as [_ Hfail]. iDestruct "H" as "[$ Hw]". iExists e,after. by iFrame.
  Qed.
End Exchange.
