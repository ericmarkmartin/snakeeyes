From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BufferLayout BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract BufferAccess.
From SnakeEyes.CAPI Require Import Unary Binary Stack StackPair Forward Branch Binding
  Ssize BufferLayout BufferAccess.
From SnakeEyes.Examples.BufferAccess Require Import Code.
Local Open Scope string_scope.

Section Access.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable format : loc -> list Z -> iProp Σ.

  Local Notation get := (acquire_api m runtime receiver address start auxiliary ticket).
  Local Notation drop := (release_api m runtime address start auxiliary ticket).
  Local Notation fill := (fill_info_api m runtime receiver owned start format).

  Lemma wp_acquire client api :
    fntbl_entry client (impl_client_acquire api) -∗ get api -∗ get client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h p v x flags w Hv) "Hh Hp Hw".
    iApply (wp_forward [("receiver", PtrOp); ("value", PtrOp); ("flags", IntOp i32)]
      client api [val_of_loc h;val_of_loc p;v] with "Hfn").
    - check_forwarder.
    - unfold int_value in *. check_arguments.
    - iApply ("Hapi" $! h p v x flags w with "[//] Hh Hp Hw").
  Qed.

  Lemma wp_release client api :
    fntbl_entry client (impl_client_release api) -∗ drop api -∗ drop client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i w err) "Hp Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_fill client api :
    fntbl_entry client (impl_client_fill api) -∗ fill api -∗ fill client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p h q len ro flags obj base n r request w Hargs) "Hh Hp Hw".
    iApply (wp_forward [("view", PtrOp); ("owner", PtrOp); ("data", PtrOp);
      ("count", IntOp ssize_t); ("readonly", IntOp i32); ("flags", IntOp i32)]
      client api [val_of_loc p;val_of_loc h;val_of_loc q;len;ro;flags] with "Hfn").
    - check_forwarder.
    - destruct Hargs as (_ & Hn & _ & Hr & Hv). unfold index_value, int_value in *.
      check_arguments.
    - iApply ("Hapi" $! p h q len ro flags obj base n r request w with "[//] Hh Hp Hw").
  Qed.

  Local Notation py_buffer := struct___cerbty_unnamed_tag_835.

  Lemma wp_length_field a p i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    view_fields address start auxiliary p i -∗
    (∀ v, ⌜index_value v (export_length (registration i))⌝ -∗
       a ↦ val_of_loc p -∗ view_fields address start auxiliary p i -∗ Φ v) -∗
    WP (use{IntOp ssize_t} ((!{PtrOp} (Val a)) at{py_buffer} "len"))%E {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha (#Hbounds & Hn & Hrest) Hk".
    iDestruct "Hn" as (v [Halign Hv]) "Hn".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_get_member _ _ p py_buffer with "Hbounds"); [apply val_to_of_loc|by eexists|].
    iNext. have Hfield : p at{py_buffer}ₗ "len" = (p +ₗ 16) by done. rewrite Hfield.
    iApply (wp_int_local _ _ _ _ _ Halign Hv with "Hn"). iIntros "Hn".
    iApply ("Hk" with "[//] Ha"). iFrame "Hbounds Hrest". iExists v. by iFrame.
  Qed.

  (* The size clients ask only for PyBUF_SIMPLE. A concrete exporter
     can discharge this precondition without handling other flags. *)
  Definition simple_get_api (api : loc) : iProp Σ :=
    (□ ∀ h p x w, receiver h x -∗ view_space p -∗ runtime w None -∗
      WP get_call api (h,p,i2v 0 i32) {{ v, ∃ out,
        ⌜val_to_Z v i32 = Some (encode_result (λ _, 0%Z) (-1) out).1⌝ ∗ receiver h x ∗
        acquisition_post m runtime view_space (view_fields address start auxiliary)
          ticket p x 0 w out }})%I.

  Lemma get_simple api : get api -∗ simple_get_api api.
  Proof.
    iIntros "#Hget !>" (h p x w) "Hh Hp Hw".
    by iApply ("Hget" $! h p (i2v 0 i32) x 0 w with "[] Hh Hp Hw").
  Qed.

  Theorem wp_size_simple client acquire_api release_api h p x w :
    fntbl_entry client (impl_client_size release_api acquire_api) -∗
    simple_get_api acquire_api -∗ drop release_api -∗
    receiver h x -∗ view_space p -∗ runtime w None -∗
    WP call_pair client h p {{ size_post m runtime receiver h p x w }}.
  Proof.
    iIntros "Hfn #Hget #Hrelease Hh Hp Hw".
    iApply (wp_pair_local (it_layout ssize_t) "receiver" "value" "result" with "Hfn");
      [done|done|done|].
    iIntros (a b t Ha Hb) "Ha Hb Ht".
    iApply wps_goto. { rewrite /pair_local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply @wp_value. simpl.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof ("Hget" $! h p x w with "Hh Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (out Hz) "[Hh Hresult]".
    iDestruct "Hresult" as (mid Hfirst) "[Hw Hp]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct out as [i|e]; simpl.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. iDestruct "Hp" as "[Hfields Hticket]".
      wps_bind. iApply (wp_length_field _ _ _ _ Hb with "Hb Hfields").
      iIntros (len Hlen) "Hb Hfields".
      iApply (wps_store _ _ _ (IntOp ssize_t) with "Ht"); first exact (val_to_Z_length _ _ _ Hlen).
      iIntros (Ht) "Ht". wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof ("Hrelease" $! p i mid None with "[$Hfields $Hticket] Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (ignored) "[Hp Hafter]".
      iDestruct "Hafter" as (after Hrelease) "Hw".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Ht Hlen with "Ht"). iIntros "Ht".
      iPoseProof (forget_int _ _ _ _ Ht Hlen with "Ht") as "Ht".
      iApply wps_return. iFrame "Ha Hb Ht Hh".
      iExists (Returned (export_length (registration i))), after. iFrame.
      iPureIntro. split; last done. apply size_success. by exists i,mid.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply wps_return. iFrame "Ha Hb Ht Hh".
      iExists (Raised e), mid. iFrame. iPureIntro. split; last done. by apply size_failure.
  Qed.

  Theorem wp_size client acquire_api release_api h p x w :
    fntbl_entry client (impl_client_size release_api acquire_api) -∗
    get acquire_api -∗ drop release_api -∗
    receiver h x -∗ view_space p -∗ runtime w None -∗
    WP call_pair client h p {{ size_post m runtime receiver h p x w }}.
  Proof.
    iIntros "Hfn Hget Hdrop Hh Hp Hw".
    iPoseProof (get_simple with "Hget") as "Hget".
    by iApply (wp_size_simple with "Hfn Hget Hdrop Hh Hp Hw").
  Qed.

  (* An exporter with a known layout determines the client's result,
     even when release changes the length of the object afterwards. *)
  Corollary wp_known_size client get_api release_api h p x w base n ro :
    (forall out mid, acquire m x 0 w out mid ->
       exists i, out = Returned i ∧ contents i = byte_buffer base n ro 0) ->
    fntbl_entry client (impl_client_size release_api get_api) -∗
    get get_api -∗ drop release_api -∗ receiver h x -∗ view_space p -∗ runtime w None -∗
    WP call_pair client h p {{ v,
      ⌜index_value v n⌝ ∗ receiver h x ∗ cleared_view p ∗
      ∃ after, ⌜size_during_export m x w (Returned n) after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hknown) "Hfn Hget Hdrop Hh Hp Hw".
    iPoseProof (wp_size with "Hfn Hget Hdrop Hh Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as ([z|e] after [Ha Hv]) "[Hw Hp]".
    - have Hsize : z = n.
      { destruct (proj1 (size_success _ _ _ _ _) Ha) as (i & mid & Hget & -> & _).
        destruct (Hknown _ _ Hget) as (j & [= ->] & Hc). by rewrite /registration Hc. }
      subst z. iFrame "Hp". iSplit; first done. iExists after. by iFrame.
    - apply size_failure in Ha. destruct (Hknown _ _ Ha) as (? & He & _). discriminate.
  Qed.
  (* The entire descriptor can be local to the caller. Both paths
     return its 80 bytes to the generated function's stack frame. *)
  Theorem wp_stack_size_simple client helper get_api release_api h x w :
    fntbl_entry client (impl_client_stack_size helper) -∗
    fntbl_entry helper (impl_client_size release_api get_api) -∗
    simple_get_api get_api -∗ drop release_api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v,
      receiver h x ∗ ∃ out after,
        ⌜size_during_export m x w out after ∧ index_value v (encode_result id (-1) out).1⌝ ∗
        runtime after (pending_error out) }}.
  Proof.
    iIntros "Hfn Hhelper Hget Hdrop Hh Hw".
    iApply (wp_one_local_layout view_layout "receiver" "view" with "Hfn"); [done|done|done|].
    iIntros (a p Ha) "Ha Hp". iApply wps_goto.
    { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
    iPoseProof (wp_size_simple with "Hhelper Hget Hdrop Hh Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hh Hpost]".
    iDestruct "Hpost" as (out after Hok) "[Hw Hp]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hp"; first by destruct out; [iApply reuse_view|].
    iFrame "Hh". iExists out,after. by iFrame.
  Qed.

  Theorem wp_stack_size client helper get_api release_api h x w :
    fntbl_entry client (impl_client_stack_size helper) -∗
    fntbl_entry helper (impl_client_size release_api get_api) -∗
    get get_api -∗ drop release_api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v,
      receiver h x ∗ ∃ out after,
        ⌜size_during_export m x w out after ∧ index_value v (encode_result id (-1) out).1⌝ ∗
        runtime after (pending_error out) }}.
  Proof.
    iIntros "Hfn Hhelper Hget Hdrop Hh Hw".
    iPoseProof (get_simple with "Hget") as "Hget".
    by iApply (wp_stack_size_simple with "Hfn Hhelper Hget Hdrop Hh Hw").
  Qed.
End Access.
