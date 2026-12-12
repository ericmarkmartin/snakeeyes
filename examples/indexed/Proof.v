From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.CAPI Require Import Indexed Ternary Reference Array Sequence.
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

  Lemma wp_tuple_ref_client client get retain p i n o w items :
    val_to_Z i ssize_t = Some n -> contents model TuplePayload w o = Some items ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    array_read_spec model runtime receiver owned_ref live address TupleBorrow get -∗
    xnewref_spec runtime owned_ref live address retain -∗
    receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p o ∗ ∃ out after,
      ⌜array_read model items w n out after⌝ ∗ new_ref_result runtime owned_ref out after v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn #Hget #Hretain Hp Hw".
    iApply (wp_indexed ssize_t _ _ _ n with "Hfn"); first done.
    iIntros (a b blocks Ha Hb) "Ha Hb".
    have Hv := val_to_Z_length _ _ _ Hi.
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha");
      [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hb"); [by right | apply val_to_of_loc | exact Hb | exact Hv |].
    iNext. iIntros (st') "Hb". rewrite (mem_cast_id_int _ _ _ Hi).
    iPoseProof ("Hget" $! p i items o w n with "[] [] Hp Hw") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (ptr) "[Hp Hpost]".
    iDestruct "Hpost" as (out after Hread) "Hborrow".
    destruct (encode_result (@Some Object) None out) as [item err] eqn:Hencoded.
    iDestruct "Hborrow" as "(%Hlive & _ & Hw)".
    iPoseProof ("Hretain" $! ptr item after err with "[] Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "(_ & Href & Hw)".
    iApply wps_return. iSplitL "Ha".
    - iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
    - iSplitL "Hb". { iExists i. by iFrame. }
      iFrame "Hp". iExists out, after. rewrite /new_ref_result Hencoded. by iFrame.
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
    iIntros (Hi Hitems) "Hfn #Hinc #Hset Hp Hq Hw".
    have Hv := val_to_Z_length _ _ _ Hi.
    iApply (wp_three client (IntOp ssize_t) with "Hfn"); first exact Hv.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hc");
      [by right | apply val_to_of_loc | exact Hc | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Hc". rewrite mem_cast_id_loc.
    iPoseProof ("Hinc" $! q (Some value) w None with "Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (ignored) "(Hq & Howned & Hw)".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply (wps_return_three api (IntOp ssize_t) with "Ha Hb Hc");
      [exact Hv | exact (mem_cast_id_int _ _ _ Hi) | done | done | done |].
    iPoseProof ("Hset" $! p i q items o value w n with "[] [] Hp Howned Hw") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost". by iFrame.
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
End Clients.
