From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Memory Indexed ParseArgs ParseUnits
  ParsePair ParseEncoded EncodedPair.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseEncoded.
From SnakeEyes.CAPI Require Import Unary Ternary Stack StackThree Forward Branch Binding
  CString Reference Ssize Memory AsciiConversion ParseArgs ParseUnits ParseProfile ParseEncoded.
Require SnakeEyes.CAPI.StringBuffers.
From SnakeEyes.Examples.ParseEncoded Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : encoding_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Local Notation parse := (encoding_api m runtime receiver token).
  Local Notation transfer := (wp_forward_encoded m runtime receiver token).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation deallocate := (free_api token MemDomain).

  Lemma wp_encode client api :
    fntbl_entry client (impl_client_encode api) -∗
    parse [false] api -∗ parse [false] client.
  Proof.
    apply (transfer [false] ["encoding";"out"] client api); [done|check_forwarder].
  Qed.

  Lemma wp_counted_encode client api :
    fntbl_entry client (impl_client_counted_encode api) -∗
    parse [true] api -∗ parse [true] client.
  Proof.
    apply (transfer [true] ["encoding";"out";"n"] client api); [done|check_forwarder].
  Qed.

  Lemma wp_encode_pair client api :
    fntbl_entry client (impl_client_encode_pair api) -∗
    parse [true;true] api -∗ parse [true;true] client.
  Proof.
    apply (transfer [true;true] ["left";"first";"n";"right";"second";"k"] client api);
      [done|check_forwarder].
  Qed.

  (* The same generated function witnesses the cleanup obligation for
     every parser-owned output. It does not read or modify a size cell. *)
  Lemma wp_clear_encoded client api :
    fntbl_entry client (impl_client_clear_encoded api) -∗
    deallocate api -∗ clear_spec token client.
  Proof.
    iIntros "#Hfn #Hfree !>" (p q bytes Hq) "[%Hp Hp] Hblock".
    destruct Hp as [Hp Hsize].
    iApply (wp_pointer_blocks "slot" with "Hfn"); [done|done|done|].
    iIntros (l Hl) "Hl". iApply wps_goto. { rewrite /pointer_blocks lookup_fmap. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (wp_free_block token MemDomain api q (StringBuffers.terminated bytes)
      with "Hfree Hblock") as "H".
    iApply (wp_wand with "H"). iIntros (ignored) "_".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
    iPoseProof (forget_pointer _ _ Hl with "Hl") as "Hl".
    iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
    iIntros (Hlayout) "Hp". iApply wps_return. iFrame.
    iPureIntro. split; first done. apply val_of_loc_n_length.
  Qed.

  Corollary wp_undo client api :
    fntbl_entry client (impl_client_clear_encoded api) -∗ deallocate api -∗
    undo_spec requested (encoded_cells token) (clear_entry client).
  Proof.
    iIntros "Hfn Hapi". iApply implement_undo. by iApply (wp_clear_encoded with "Hfn Hapi").
  Qed.

  Definition length_of (out : unit_result write E) :=
    match out with Returned (Placed data,_) => character_count data | _ => -1 end.

  Theorem wp_encoded_size client api free h f c t x a fmt w :
    target a = Allocate ->
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling a) fmt ->
    fntbl_entry client (impl_client_encoded_size free api) -∗
    parse [true] api -∗ deallocate free -∗
    input h t -∗ name f fmt -∗ optional_cstring_fraction c (encoding a) -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) c.1 {{ v, input h t ∗ name f fmt ∗
      optional_cstring_fraction c (encoding a) ∗ ∃ out after,
      ⌜convert m a x w out after ∧ index_value v (length_of out)⌝ ∗
      runtime after (unit_error out) }}.
  Proof.
    iIntros (Hmode Ht Hfmt) "Hfn Hapi #Hfree Hh Hfmt Hc Hw".
    iApply (wp_three_pair (void*) (it_layout ssize_t) "args" "fmt" "encoding" "data" "n"
      with "Hfn"); [done|done|done|].
    iIntros (l k j p n Hl Hk Hj) "Hl Hk Hj Hp Hn".
    iApply wps_goto. { rewrite /three_pair_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /=. wps_bind.
    iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
    iIntros (Hp) "Hp".
    iPoseProof (wp_allocate m runtime receiver token api h f c p n t x a fmt w Hmode Ht Hfmt
      with "Hapi Hh Hfmt Hc [Hp] Hn Hw") as "H".
    { rewrite /cell. iFrame. iPureIntro. split; first done. apply val_of_loc_n_length. }
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wp_ptr_local _ _ _ Hj with "Hj"). iIntros "Hj".
    iPoseProof (forget_pointer _ _ Hl with "Hl") as "Hl".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
    iPoseProof (forget_pointer _ _ Hj with "Hj") as "Hj".
    iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hfmt & Hc & H)".
    iDestruct "H" as (out after [Hv Hstep]) "[Hw H]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct out as [[y flag]|[partial e]]; simpl.
    - destruct y as [data|],flag; try done.
      iDestruct "H" as "[Hn H]". iDestruct "H" as (q bs Hdata) "[[_ Hp] Hblock]".
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hp with "Hp"). iIntros "Hp".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iPoseProof (wp_free_block token MemDomain free q (StringBuffers.terminated bs)
        with "Hfree Hblock") as "H".
      iApply (wp_wand with "H"). iIntros (ignored) "_".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iDestruct "Hn" as (z [Hn Hz]) "Hn".
      iApply (wp_int_local _ _ _ _ _ Hn Hz with "Hn"). iIntros "Hn".
      iPoseProof (forget_int _ _ _ _ Hn Hz with "Hn") as "Hn".
      iApply wps_return. iFrame "Hl Hk Hj Hp Hn Hh Hfmt Hc".
      iExists (Returned (Placed data,true)),after. by iFrame.
    - iDestruct "H" as "[[_ Hp] Hn]".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
      iApply wps_return. iFrame "Hl Hk Hj Hp Hn Hh Hfmt Hc".
      iExists (Raised (partial,e)),after. by iFrame.
  Qed.

  (* Handle all three reasons for failure of an et#es# client whose
     first source contains bytes and whose second source is invalid.
     Allocation and capacity failures stop before reading the latter. *)
  Theorem wp_raw_then_invalid client api h f d1 d2 t x y data fmt w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x;y] ->
    matches_body (spelling (requested d1) ++ spelling (requested d2)) fmt ->
    actual d1 = true -> actual d2 = true ->
    route m (requested d1) x w = Raw data -> needed data <= limit m ->
    (forall mid, release m x w mid -> route m (requested d2) y mid = Invalid) ->
    fntbl_entry client (impl_client_encode_pair api) -∗ parse [true;true] api -∗
    input h t -∗ name f fmt -∗
    encoded_cells token d1 Unchanged -∗ encoded_cells token d2 Unchanged -∗ runtime w None -∗
    WP unit_call spread client (h,f,[d1;d2]) {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      input h t ∗ name f fmt ∗ ∃ r e after,
      ⌜outcome r = Raised e ∧ trace m (target (requested d1)) (requested d2) x y data w r after⌝ ∗
      slots (encoded_slot token) [requested d1;requested d2] [d1;d2] (outputs r) ∗
      runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hd1 Hd2 Hraw Hlen Hbad) "Hfn Hapi Ht Hfmt Hd1 Hd2 Hw".
    have Hshape : shape [true;true] [d1;d2] by rewrite /shape /= Hd1 Hd2.
    iPoseProof (wp_encode_pair with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_two spread (shape [true;true]) (encoded m) runtime input (encoded_slot token)
      client h f d1 d2 t (requested d1) (requested d2) x y fmt w Ht Hfmt Hshape
      with "Hclient Ht Hfmt [Hd1] [Hd2] Hw") as "H"; try by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hd Hw]".
    apply (raw_then_invalid m _ _ _ _ _ _ _ _ Hraw Hlen Hbad) in Hrun.
    destruct (trace_error m _ _ _ _ _ _ _ _ Hrun) as (e & He).
    rewrite He in Hv. iSplit; first done. iExists r,e,after.
    iEval (rewrite He) in "Hw". by iFrame.
  Qed.
End Clients.
