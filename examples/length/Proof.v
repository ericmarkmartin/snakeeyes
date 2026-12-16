From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length ContainerSize Indexed.
From SnakeEyes.CAPI Require Import Size Unary Binary ContainerSize Stack StackPair Branch IntBranch Indexed Array.
From SnakeEyes.Examples.Length Require Import Code.

Local Open Scope string_scope.

Section Client.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_client_length client size p Φ :
    fntbl_entry client (impl_client_length size) -∗
    WP call_ptr size p {{ Φ }} -∗ WP call_ptr client p {{ Φ }}.
  Proof. apply wp_forward_ptr. Qed.

  (* Only the true branch enters PyObject_Size. Both early returns
     sign-extend the exact int returned by the truth primitive. *)
  Lemma wp_client_guarded_length client truth size p Φ :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    WP call_ptr truth p {{ v, ∃ k, ⌜val_to_Z v i32 = Some k⌝ ∗
      ((⌜k = 0 ∨ k = -1⌝ ∗ (∀ u, ⌜val_to_Z u ssize_t = Some k⌝ -∗ Φ u)) ∨
       (⌜k = 1⌝ ∗ WP call_ptr size p {{ Φ }})) }} -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall".
    iApply (wp_one_local_layout (it_layout i32) "receiver" "status" with "Hfn");
      [done|done|done|].
    iIntros (a m Ha) "Ha Hm". rewrite /local_blocks /frame_post.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (k Hv) "H".
    iApply (wps_store _ _ _ (IntOp i32) _ _ (val_to_Z_length _ _ _ Hv) with "Hm").
    iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
    iApply (wp_int_lt _ _ _ _ 1); [exact Hv|apply (i2v_bool_Some true)|].
    iNext. iApply wps_if; first apply i2v_bool_Some.
    iDestruct "H" as "[[%Hk Hreturn]|[-> H]]".
    - rewrite (bool_decide_true (k < 1)); last lia. simpl.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
      have Hfit : k ∈ ssize_t by destruct Hk as [-> | ->].
      destruct (val_of_Z_is_Some (val_to_byte_prov v) ssize_t k Hfit) as [u Hu].
      iApply (wp_cast_int _ _ u k); [exact Hv|done|]. iNext. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm". iFrame "Hm".
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iApply "Hreturn". iPureIntro. exact (val_to_of_Z _ _ _ _ Hu).
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "H"). iIntros (u) "H". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
      iFrame "Hm H". by iApply (forget_pointer with "Ha").
  Qed.

  (* The two clients differ only in the local promoted on each
     branch. [second_on_true] selects the AND form. *)
  Definition operand_body (second_on_true : bool) :=
    if second_on_true then impl_client_object_and else impl_client_object_or.
  Definition operand_pointer (second_on_true : bool) (p q : loc) b :=
    if Bool.eqb second_on_true b then q else p.

  Local Ltac operand_jump :=
    iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl].

  Local Ltac operand_exit Ha Hb Hm Hv :=
    iApply wps_return;
    iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm";
    iFrame "Hm H";
    iSplitL "Ha"; [by iApply (forget_pointer with "Ha")|by iApply (forget_pointer with "Hb")].

  Lemma wp_client_operand second_on_true client test promote p q Φ :
    fntbl_entry client (operand_body second_on_true test promote) -∗
    WP call_ptr test p {{ v, ∃ k, ⌜val_to_Z v i32 = Some k⌝ ∗
      ((⌜k = -1⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
       (∃ b, ⌜k = bool_to_Z b⌝ ∗
        WP call_ptr promote (operand_pointer second_on_true p q b) {{ Φ }})) }} -∗
    WP call_pair client p q {{ Φ }}.
  Proof.
    iIntros "Hfn Htest". destruct second_on_true.
    all: iApply (wp_pair_local (it_layout i32) "x" "y" "truth" with "Hfn");
      [done|done|done|];
      iIntros (a b m Ha Hb) "Ha Hb Hm"; rewrite /pair_local_blocks;
      iApply wps_goto; [rewrite lookup_fmap; reflexivity|];
      iNext; rewrite /subst_stmt /subst_l /subst /=; wps_bind;
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"); iIntros "Ha";
      iApply (wp_wand with "Htest"); iIntros (v) "H"; iDestruct "H" as (k Hv) "H";
      iApply (wps_store _ _ _ (IntOp i32) _ _ (val_to_Z_length _ _ _ Hv) with "Hm");
      iIntros (Hm) "Hm"; wps_bind; iApply wp_left_operand;
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"); iIntros "Hm";
      iApply (wp_int_lt _ _ _ _ 0); [exact Hv|done|];
      iNext; iApply wps_if; [apply i2v_bool_Some|];
      iDestruct "H" as "[[-> H]|H]";
      [simpl; operand_jump; operand_exit Ha Hb Hm Hv|].
    all: iDestruct "H" as (answer ->) "H";
      rewrite (bool_decide_false (bool_to_Z answer < 0)); [|destruct answer; simpl; lia]; simpl;
      do 2 operand_jump; wps_bind; iApply wp_left_operand;
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"); iIntros "Hm";
      iApply (wp_int_eq _ _ _ _ 0); [exact Hv|done|];
      iNext; iApply wps_if; [apply i2v_bool_Some|];
      destruct answer; simpl; [do 2 operand_jump|operand_jump].
    all: wps_bind;
      first [iApply (wp_call_pointer _ _ _ _ Ha with "Ha"); iIntros "Ha"
            |iApply (wp_call_pointer _ _ _ _ Hb with "Hb"); iIntros "Hb"];
      iApply (wp_wand with "H"); iIntros (u) "H"; operand_exit Ha Hb Hm Hv.
  Qed.

  (* Both generated bodies first branch on the status of the
     self-append. Expose the expression returned on success. *)
  Local Ltac append_branch :=
    let Ha := fresh "Ha" in let Hv := fresh "Hv" in
    iIntros "Hfn Hcall";
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|];
    iIntros (a Ha) "Ha"; rewrite /pointer_blocks;
    iApply wps_goto; [rewrite lookup_fmap; reflexivity|];
    iNext; rewrite /subst_stmt /subst_l /subst /=; wps_bind;
    iApply wp_left_operand; iApply wp_call_bind; iApply @wp_value; simpl;
    do 2 (iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha");
    iApply (wp_wand with "Hcall"); iIntros (v) "[[%Hv H] | [%Hv H]]";
    (iApply (wp_int_lt _ _ _ _ 0); [exact Hv|apply (i2v_bool_Some false)|]);
    (iNext; iApply wps_if; [apply i2v_bool_Some|simpl]).

  Local Ltac append_error :=
    iApply wps_goto; [rewrite lookup_fmap; reflexivity|];
    iNext; simpl; wps_bind; iApply wp_operand;
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]; iNext;
    iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]; iNext;
    iApply wps_return; iFrame "H"; by iApply (forget_pointer with "Ha").

  (* The same local supplies both arguments of PyList_Append. The
     first call determines whether control reaches the size call. *)
  Lemma wp_client_append_length client append size p Φ :
    fntbl_entry client (impl_client_append_length append size) -∗
    WP call_pair append p p {{ v,
      (⌜val_to_Z v i32 = Some 0⌝ ∗ WP call_ptr size p {{ Φ }}) ∨
      (⌜val_to_Z v i32 = Some (-1)⌝ ∗ Φ (i2v (-1) ssize_t)) }} -∗
    WP call_ptr client p {{ Φ }}.
  Proof.
    append_branch.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "H"). iIntros (result) "H". iApply wps_return.
      iFrame "H". by iApply (forget_pointer with "Ha").
    - append_error.
  Qed.

  Lemma wp_client_append_box_truth client append p Φ :
    fntbl_entry client (impl_client_append_box_truth append) -∗
    WP call_pair append p p {{ Φ }} -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    do 2 (iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha").
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iApply wps_return. iFrame "Hv". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_client_append_box_length client append p Φ :
    fntbl_entry client (impl_client_append_box_length append) -∗
    WP call_pair append p p {{ v,
      (⌜val_to_Z v i32 = Some 0⌝ ∗ Φ (i2v 7 ssize_t)) ∨
      (⌜val_to_Z v i32 = Some (-1)⌝ ∗ Φ (i2v (-1) ssize_t)) }} -∗
    WP call_ptr client p {{ Φ }}.
  Proof.
    append_branch.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      wps_bind. iApply (wp_cast_int _ _ (i2v 7 ssize_t) 7); [done|done|].
      iNext. iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
    - append_error.
  Qed.

  (* PyObject_Size leaves an arbitrary successful length or a
     failure sentinel. Both wrappers use the post-call receiver. *)
  Local Ltac length_branch :=
    let Ha := fresh "Ha" in let Hv := fresh "Hv" in
    let out := fresh "out" in let n := fresh "n" in let Hn := fresh "Hn" in
    iIntros "Hfn Hcalls";
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|];
    iIntros (a Ha) "Ha"; rewrite /pointer_blocks;
    iApply wps_goto; [rewrite lookup_fmap; reflexivity|];
    iNext; rewrite /subst_stmt /subst_l /subst /=; wps_bind;
    iApply wp_left_operand; iApply (wp_call_pointer _ _ _ _ Ha with "Ha"); iIntros "Ha";
    iApply (wp_wand with "Hcalls"); iIntros (v) "H"; iDestruct "H" as (out Hv) "H";
    iApply wp_right_operand; iApply (wp_cast_int _ _ (i2v 0 ssize_t) 0); [done|done|];
    iNext; iApply (wp_int_lt _ _ _ _ 0); [exact Hv|done|];
    iNext; iApply wps_if; [apply i2v_bool_Some|]; destruct out as [n|e]; simpl;
    [(have Hn : ¬ (length_Z n < 0)%Z by apply Z.nlt_ge, length_nonnegative);
      rewrite (bool_decide_false _ Hn); simpl;
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl])
    |iApply wps_goto; [rewrite lookup_fmap; reflexivity|]; iNext; simpl].

  Lemma wp_client_list_size_after_len {E : Type} client size direct p Φ :
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗
    WP call_ptr size p {{ v, ∃ out : api_result (length_value (max_int ssize_t)) E,
      ⌜size_encoding v out⌝ ∗
      match out with
      | Returned _ => WP call_ptr direct p {{ Φ }}
      | Raised _ => Φ (i2v (-1) ssize_t)
      end }} -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    length_branch.
    - wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "H"). iIntros (u) "Hpost". iApply wps_return.
      iFrame "Hpost". by iApply (forget_pointer with "Ha").
    - wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
      iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_client_item_after_len {E : Type} client size get p Φ :
    fntbl_entry client (impl_client_item_after_len get size) -∗
    WP call_ptr size p {{ v, ∃ out : api_result (length_value (max_int ssize_t)) E,
      ⌜size_encoding v out⌝ ∗
      match out with
      | Returned _ => WP call_index get p (i2v 2 ssize_t) {{ Φ }}
      | Raised _ => Φ (val_of_loc NULL_loc)
      end }} -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    length_branch.
    - wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_cast_int _ _ (i2v 2 ssize_t) 2); [done|done|]. iNext.
      iApply (wp_wand with "H"). iIntros (u) "Hpost". iApply wps_return.
      iFrame "Hpost". by iApply (forget_pointer with "Ha").
    - iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_client_length_alias client length p Φ :
    fntbl_entry client (impl_client_length_alias length) -∗
    WP call_ptr length p {{ Φ }} -∗ WP call_ptr client p {{ Φ }}.
  Proof. apply wp_forward_ptr. Qed.

  Lemma wp_box_length box p Φ :
    fntbl_entry box impl_box_length -∗ Φ (i2v 7 ssize_t) -∗
    WP call_ptr box p {{ Φ }}.
  Proof.
    iIntros "Hfn Hpost". iApply (wp_unary with "Hfn").
    iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_cast_int _ _ (i2v 7 ssize_t) 7); [done | done |].
    iNext. iApply wps_return. iFrame "Hpost".
    iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.

End Client.

Section RuntimeBoundary.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable lookup : World -> Object -> option Slot.
  Variable missing_error : Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World ->
    api_result (length_value (max_int ssize_t)) Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  (* The binding supplies evidence that this pointer denotes a live object. *)
  Variable receiver : loc -> Object -> iProp Σ.

  Lemma wp_client_result client size p o w :
    fntbl_entry client (impl_client_length size) -∗
    size_spec lookup missing_error invoke runtime receiver size -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ v, ∃ r err after,
      ⌜val_to_Z v ssize_t = Some r⌝ ∗
      ⌜(0 <= r <= max_int ssize_t /\ err = None) \/
        (r = -1 /\ exists e, err = Some e)⌝ ∗ receiver p o ∗ runtime after err }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw". iApply (wp_client_length with "Hfn").
    iApply (wp_size_result with "Hapi Hp Hw").
  Qed.
  Lemma wp_length_alias_result client api p o w :
    fntbl_entry client (impl_client_length_alias api) -∗
    size_spec lookup missing_error invoke runtime receiver api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ size_post lookup missing_error invoke runtime receiver p o w }}.
  Proof.
    iIntros "Hclient #Hapi Hp Hw". iApply (wp_client_length_alias with "Hclient").
    iApply ("Hapi" with "Hp Hw").
  Qed.
End RuntimeBoundary.

(* A witness for the known-slot case. Every admitted receiver dispatches to
   the same slot. The specialized Size entry point forwards to its address.
   World, exception representation and receiver ownership remain abstract. *)
Section BoxInstance.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Let lookup_box (_ : World) (_ : Object) := Some tt.
  Let missing_box (_ : Object) (_ : World) (_ : Exception) (_ : World) := False.
  Local Lemma seven_fits : 0 <= 7 <= max_int ssize_t.
  Proof. split; compute; discriminate. Qed.

  Let seven := make_length 7 seven_fits.
  Let invoke_box (_ : unit) (_ : Object) (w : World)
      (out : api_result (length_value (max_int ssize_t)) Exception) (after : World) :=
    out = Returned seven /\ after = w.

  Lemma box_size_spec size box :
    fntbl_entry size (impl_client_length box) -∗
    fntbl_entry box impl_box_length -∗
    size_spec lookup_box missing_box invoke_box runtime receiver size.
  Proof.
    iIntros "#Hsize #Hbox !#" (p o w) "Hp Hw".
    iApply (wp_client_length with "Hsize"). iApply (wp_box_length with "Hbox").
    iExists 7, None, w. iFrame. iSplit; first done.
    iPureIntro. exists (Returned seven). split; last done.
    eapply Dispatch with (s := tt); done.
  Qed.

  Theorem wp_client_selected_box client size box p o w :
    fntbl_entry client (impl_client_length size) -∗
    fntbl_entry size (impl_client_length box) -∗
    fntbl_entry box impl_box_length -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 7⌝ ∗
                               receiver p o ∗ runtime w None }}.
  Proof.
    iIntros "Hclient Hsize Hbox Hp Hw".
    iApply (wp_client_length with "Hclient").
    iApply (wp_size_known_length lookup_box missing_box invoke_box
      runtime receiver size p o w tt seven with "[Hsize Hbox] Hp Hw");
      [done | done |].
    iApply (box_size_spec with "Hsize Hbox").
  Qed.
End BoxInstance.

Section Containers.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable view : container_view World Object (max_int ssize_t).
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Lemma wp_container_client kind client api p o w n :
    view kind w o = Some n ->
    fntbl_entry client (match kind with
      | ListItems => impl_client_list_size api
      | TupleItems => impl_client_tuple_size api
      | BytesOctets => impl_client_bytes_size api
      | DictEntries => impl_client_dict_size api
      | SetEntries => impl_client_set_size api
      | ByteArrayOctets => impl_client_bytearray_size api
      | UnicodePoints => impl_client_unicode_size api
      end) -∗
    container_size_spec view runtime receiver kind api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (length_Z n)⌝ ∗
                              receiver p o ∗ runtime w None }}.
  Proof.
    iIntros (Hview) "Hclient #Hapi Hp Hw".
    destruct kind; iApply (wp_forward_ptr with "Hclient");
      iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Context {Slot : Type}.
  Variable lookup : World -> Object -> option Slot.
  Variable missing : Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World ->
    api_result (length_value (max_int ssize_t)) Exception -> World -> Prop.

  (* A successful override may resize the list and report an unrelated
     number. Read the current storage only after checking the sentinel. *)
  Theorem wp_list_size_after_len client size direct p o w :
    readable_after view ListItems (length_call (max_int ssize_t) lookup missing invoke) o w ->
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗
    size_spec lookup missing invoke runtime receiver size -∗
    container_size_spec view runtime receiver ListItems direct -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ payload_post view runtime receiver lookup missing invoke
                             ListItems p o w }}.
  Proof.
    iIntros (Hview) "Hfn Hsize Hdirect Hp Hw".
    iPoseProof (wp_size_then_payload_calls view runtime receiver lookup missing invoke
      ListItems size direct p o w Hview with "Hsize Hdirect Hp Hw") as "Hcalls".
    by iApply (wp_client_list_size_after_len with "Hfn Hcalls").
  Qed.

  Corollary wp_resized_list client size direct p o w slot reported after actual :
    lookup w o = Some slot ->
    (∀ out final, invoke slot o w out final -> out = Returned reported ∧ final = after) ->
    view ListItems after o = Some actual ->
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗
    size_spec lookup missing invoke runtime receiver size -∗
    container_size_spec view runtime receiver ListItems direct -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (length_Z actual)⌝ ∗
                              receiver p o ∗ runtime after None }}.
  Proof.
    iIntros (Hslot Hcallback Hactual) "Hfn Hsize Hdirect Hp Hw".
    have Hknown : ∀ out final,
        length_call (max_int ssize_t) lookup missing invoke o w out final ->
        out = Returned reported ∧ final = after.
    { intros out final Hcall. exact (Hcallback _ _ (known_slot Hslot Hcall)). }
    iApply (wp_wand with "[Hfn Hsize Hdirect Hp Hw]").
    { iApply (wp_list_size_after_len with "Hfn Hsize Hdirect Hp Hw").
      intros n final Hcall. destruct (Hknown _ _ Hcall) as [_ ->]. eauto. }
    iIntros (v) "H". iDestruct "H" as (out Hv final Hstep) "[$ Hw]".
    destruct out as [n|e].
    - destruct Hstep as [[first Hcall] Hread]. destruct (Hknown _ _ Hcall) as [_ ->].
      rewrite Hactual in Hread. injection Hread as ->. by iFrame.
    - destruct (Hknown _ _ Hstep) as [Hbad _]. discriminate.
  Qed.
End Containers.

Section ProtocolLengths.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable sequence mapping : World -> Object -> option Slot.
  Variable missing_error : length_protocol -> Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World ->
    api_result (length_value (max_int ssize_t)) Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Local Definition length_client protocol (alias : bool) :=
    match protocol, alias with
    | SequenceSize, false => impl_client_sequence_size
    | SequenceSize, true => impl_client_sequence_length
    | MappingSize, false => impl_client_mapping_size
    | MappingSize, true => impl_client_mapping_length
    | ObjectSize, false => impl_client_length
    | ObjectSize, true => impl_client_length_alias
    end.

  Let lookup protocol w o := select_length protocol (sequence w o) (mapping w o).

  Lemma wp_protocol_size protocol alias client api p o w :
    fntbl_entry client (length_client protocol alias api) -∗
    size_spec (lookup protocol) (missing_error protocol) invoke runtime receiver api -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ size_post (lookup protocol) (missing_error protocol)
                                      invoke runtime receiver p o w }}.
  Proof.
    iIntros "Hclient #Hapi Hp Hw".
    destruct protocol, alias;
      iApply (wp_forward_ptr with "Hclient"); iApply ("Hapi" with "Hp Hw").
  Qed.
End ProtocolLengths.

Section Item.
  Context `{!refinedcG Σ}.
  Context {W O Slot E : Type}.
  Variable lookup : W -> O -> option Slot.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : Slot -> O -> W -> api_result (length_value (max_int ssize_t)) E -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable model : array_model W O E.
  Local Notation run_size := (length_call (max_int ssize_t) lookup missing invoke).

  (* The length need not equal the payload count. A subsequent
     PyList_GetItem reads the row of the post-call world and may
     raise its own index error. Success transfers a borrow only. *)
  Theorem wp_item_after_len client size get p x w :
    (∀ n mid, run_size x w (Returned n) mid -> is_Some (contents model ListPayload mid x)) ->
    fntbl_entry client (impl_client_item_after_len get size) -∗
    size_spec lookup missing invoke runtime receiver size -∗
    array_read_spec model runtime receiver owned_ref live address ListBorrow get -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ∃ out mid, ⌜run_size x w out mid⌝ ∗
      match out with
      | Returned _ => ∃ items, ⌜contents model ListPayload mid x = Some items⌝ ∗
          array_read_post model runtime receiver owned_ref live address ListBorrow p items x mid 2 v
      | Raised e => ⌜v = val_of_loc NULL_loc⌝ ∗ receiver p x ∗ runtime mid (Some e)
      end }}.
  Proof.
    iIntros (Hvalid) "Hclient Hsize #Hget Hp Hw".
    iApply (wp_client_item_after_len (E := E) with "Hclient").
    iEval (rewrite size_spec_equiv) in "Hsize".
    iPoseProof ("Hsize" with "Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv mid Hstep) "[Hp Hw]".
    iExists out. iSplit; first done. destruct out as [n|e].
    - destruct (Hvalid _ _ Hstep) as [items Hrow].
      iPoseProof ("Hget" $! p (i2v 2 ssize_t) items x mid 2 with "[] [] Hp Hw") as "H"; try done.
      iApply (wp_wand with "H"). iIntros (u) "H".
      iExists (Returned n),mid. iSplit; first done. iExists items. by iFrame.
    - iExists (Raised e),mid. by iFrame.
  Qed.
End Item.
