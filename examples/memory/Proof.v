From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Contract Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Forward Stack Output Branch Memory.
From SnakeEyes.Examples.Memory Require Import Code.

Definition malloc_body d :=
  match d with
  | RawDomain => impl_client_raw_malloc
  | MemDomain => impl_client_mem_malloc
  | ObjectDomain => impl_client_obj_malloc
  end.

Definition calloc_body d :=
  match d with
  | RawDomain => impl_client_raw_calloc
  | MemDomain => impl_client_mem_calloc
  | ObjectDomain => impl_client_obj_calloc
  end.

Definition realloc_body d :=
  match d with
  | RawDomain => impl_client_raw_realloc
  | MemDomain => impl_client_mem_realloc
  | ObjectDomain => impl_client_obj_realloc
  end.

Definition free_body d :=
  match d with
  | RawDomain => impl_client_raw_free
  | MemDomain => impl_client_mem_free
  | ObjectDomain => impl_client_obj_free
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wp_malloc d client api :
    fntbl_entry client (malloc_body d api) -∗ malloc_api token d api -∗ malloc_api token d client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n Hv).
    iPoseProof ("Hapi" $! v n with "[//]") as "Hcall".
    unfold size_arg in Hv. destruct d;
      iApply (wp_forward [("size", IntOp size_t)] client api [v] with "Hfn Hcall");
      (check_forwarder || check_arguments).
  Qed.

  Lemma wp_calloc d client api :
    fntbl_entry client (calloc_body d api) -∗ calloc_api token d api -∗ calloc_api token d client.
  Proof.
    iIntros "#Hfn #Hapi !>" (a b n k Ha Hb).
    iPoseProof ("Hapi" $! a b n k with "[//] [//]") as "Hcall".
    unfold size_arg in Ha, Hb. destruct d;
      iApply (wp_forward [("count", IntOp size_t); ("size", IntOp size_t)]
        client api [a;b] with "Hfn Hcall"); (check_forwarder || check_arguments).
  Qed.

  Lemma wp_realloc d client api :
    fntbl_entry client (realloc_body d api) -∗
    realloc_api token d api -∗ realloc_api token d client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v old n Hv) "Hold".
    iPoseProof ("Hapi" $! p v old n with "[//] Hold") as "Hcall".
    unfold size_arg in Hv. destruct d;
      iApply (wp_forward [("receiver", PtrOp); ("size", IntOp size_t)]
        client api [val_of_loc p;v] with "Hfn Hcall"); (check_forwarder || check_arguments).
  Qed.

  Lemma wp_free d client api :
    fntbl_entry client (free_body d api) -∗ free_api token d api -∗ free_api token d client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p old) "Hold".
    iPoseProof ("Hapi" $! p old with "Hold") as "Hcall".
    destruct d;
      iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] emp
        with "Hfn Hcall"); (check_forwarder || check_arguments).
  Qed.

  Local Lemma allocated_test d p data :
    owned_block token d p data -∗ wp_if_precond p ∗ owned_block token d p data.
  Proof.
    iIntros "[Ht Hb]". iDestruct (heap_mapsto_loc_in_bounds_0 with "Hb") as "#Hbounds".
    iSplitR; first by iApply wp_if_precond_alloc. by iFrame.
  Qed.

  Definition kept p old n r : iProp Σ :=
    ((⌜r = val_of_loc p⌝ ∗ input_block NULL_loc (owned_block token) MemDomain p old) ∨
     ∃ q data, ⌜val_to_loc r = Some q ∧ q ≠ NULL_loc ∧ resized (max_int ssize_t) old n data⌝ ∗
       owned_block token MemDomain q data)%I.

  (* Both in-place and moving success consume the original ticket.
     Only on a null result from realloc does the client reuse it. *)
  Lemma wp_resize_or_keep client api p old v n :
    size_arg v n ->
    fntbl_entry client (impl_client_resize_or_keep api) -∗ realloc_api token MemDomain api -∗
    input_block NULL_loc (owned_block token) MemDomain p old -∗
    WP call_index client p v {{ kept p old n }}.
  Proof.
    iIntros (Hv) "Hfn #Hapi Hold". unfold size_arg in Hv.
    have Hvlen := val_to_Z_length _ _ _ Hv.
    iApply (wp_call (val_of_loc client) [val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (tmp rest ->) "[Htmp Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? extra ? Hb Hextra]; subst. inversion Hextra; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ r, (a ↦|void*| ∗ b ↦|it_layout size_t| ∗ tmp ↦|void*| ∗ kept p old n r)%I).
      iSplitL "Ha Hb Htmp Hold"; last first.
      { iIntros (r) "(Ha & Hb & Htmp & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha");
        [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
      iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iDestruct (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      iPoseProof ("Hapi" $! p v old n with "[//] Hold") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "Hpost".
      iDestruct "Hpost" as (q Hr) "Hresult". destruct (ptr_layout _ _ Hr) as [Hlen Hcast].
      iApply (wps_store _ _ _ PtrOp _ _ Hlen with "Htmp"). iIntros (Htmp) "Htmp".
      wps_bind. iApply (wp_deref with "Htmp");
        [by right|apply val_to_of_loc|exact Htmp|done|].
      iNext. iIntros (st') "Htmp". rewrite Hcast.
      iDestruct "Hresult" as "[[-> Hold]|Hnew]".
      + iApply (wps_if_ptr _ _ _ _ _ NULL_loc _ Hr with "[]"); first iApply wp_if_precond_null.
        rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_deref with "Ha");
          [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
        iNext. iIntros (st2) "Ha". rewrite mem_cast_id_loc. iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Ha Hb".
        iSplitL "Htmp"; [iExists r; by iFrame|]. iLeft. by iFrame.
      + iDestruct "Hnew" as (data [Hnz Hsize]) "Hblock".
        iDestruct (allocated_test with "Hblock") as "[Htest Hblock]".
        iApply (wps_if_ptr with "Htest"); first done. rewrite bool_decide_true; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_deref with "Htmp");
          [by right|apply val_to_of_loc|exact Htmp|done|].
        iNext. iIntros (st2) "Htmp". rewrite Hcast. iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Ha Hb".
        iSplitL "Htmp"; [iExists r; by iFrame|]. iRight. iExists q,data. by iFrame.
  Qed.
  (* A successful one-byte calloc is readable. The client releases the
     allocation before returning the saved integer. *)
  Lemma wp_read_zero client calloc free :
    fntbl_entry client (impl_client_read_zero calloc free) -∗
    calloc_api token MemDomain calloc -∗ free_api token MemDomain free -∗
    WP Call (Val client) [] {{ v, ⌜val_to_Z v i32 = Some 0 ∨ val_to_Z v i32 = Some (-1)⌝ }}.
  Proof.
    iIntros "Hfn #Hcalloc #Hfree". iApply (wp_call (val_of_loc client) [] with "Hfn").
    - apply val_to_of_loc.
    - constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals". inversion Hlayout; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|a [|b [|? ?]]]; try discriminate. simpl.
      iDestruct "Hlocals" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|it_layout i32| ∗
        ⌜val_to_Z v i32 = Some 0 ∨ val_to_Z v i32 = Some (-1)⌝)%I).
      iSplitL "Ha Hb"; last first.
      { iIntros (v) "(Ha & Hb & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      do 2 (iApply (wp_cast_int _ _ (i2v 1 size_t) 1); [done|done|]; iNext).
      iPoseProof ("Hcalloc" $! (i2v 1 size_t) (i2v 1 size_t) 1 1 with "[] []") as "Hcall"; try done.
      iApply (wp_wand with "Hcall"). iIntros (r) "Hpost".
      iDestruct "Hpost" as (p Hr) "Hresult".
      iApply (wp_cast_loc _ _ p); first done. iNext.
      destruct (ptr_layout _ _ Hr) as [Hlenr Hcast].
      iApply (wps_store _ _ _ PtrOp _ _ Hlenr with "Ha"). iIntros (Ha) "Ha".
      wps_bind. iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|done|].
      iNext. iIntros (st) "Ha". rewrite Hcast.
      iDestruct "Hresult" as "[->|Hnew]".
      + iApply (wps_if_ptr _ _ _ _ _ NULL_loc _ Hr with "[]"); first iApply wp_if_precond_null.
        rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return. iFrame "Hb". iSplitL "Ha"; [iExists r; by iFrame|].
        iPureIntro. right. done.
      + iDestruct "Hnew" as (data [Hnz Halloc]) "Hblock".
        iDestruct (allocated_test with "Hblock") as "[Htest Hblock]".
        iApply (wps_if_ptr with "Htest"); first done. rewrite bool_decide_true; last done.
        have -> : data = [zero_byte] := calloc_bytes _ _ _ _ _ Halloc.
        destruct (val_of_to_loc _ _ Hr) as [->|[_ ->]]; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. wp_bind.
        iApply (wp_deref with "Ha");
          [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
        iNext. iIntros (st1) "Ha". rewrite mem_cast_id_loc.
        iDestruct "Hblock" as "[Ht Hdata]". wp_bind.
        iApply (wp_deref with "Hdata");
          [by right|apply val_to_of_loc|by apply has_layout_loc_1|done|].
        iNext. iIntros (st2) "Hdata".
        have Hzero : val_to_Z [zero_byte] u8 = Some 0 by done.
        rewrite (mem_cast_id_int _ _ _ Hzero).
        iApply (wp_cast_int _ _ (i2v 0 i32) 0); [done|done|]. iNext.
        iApply (wps_store _ _ _ (IntOp i32) with "Hb"); first done.
        iIntros (Hb) "Hb". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Ha");
          [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
        iNext. iIntros (st3) "Ha". rewrite mem_cast_id_loc.
        iPoseProof (wp_free_block token MemDomain free p [zero_byte] with "Hfree [$Ht $Hdata]") as "Hrelease".
        iApply (wp_wand with "Hrelease"). iIntros (ignored) "_".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_int_local _ _ _ 0 _ Hb with "Hb"); first done.
        iIntros "Hb". iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_int _ _ _ 0 Hb with "Hb") as "Hb"; first done.
        iFrame. iPureIntro. left. done.
  Qed.
End Clients.
