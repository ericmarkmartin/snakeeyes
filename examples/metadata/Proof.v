From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text AsciiConversion Metadata.
From SnakeEyes.Iris Require Import Contract Metadata.
From SnakeEyes.CAPI Require Import Unary Nullary Stack AsciiConversion Metadata.
From SnakeEyes.Examples.Metadata Require Import Code.

Definition info_client key :=
  match key with
  | BuildInfo => impl_client_build
  | Compiler => impl_client_compiler
  | Copyright => impl_client_copyright
  | Platform => impl_client_platform
  | Version => impl_client_version
  end.

Definition path_client key :=
  match key with
  | SearchPath => impl_client_path
  | Prefix => impl_client_prefix
  | ExecPrefix => impl_client_exec_prefix
  | ProgramFullPath => impl_client_program_full_path
  | ProgramName => impl_client_program_name
  | PythonHome => impl_client_home
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable b : build.
  Variable address : information -> loc.
  Variable configured : paths -> iProp Σ.

  Lemma wp_info key client api :
    fntbl_entry client (info_client key api) -∗
    info_api b address key api -∗ info_api b address key client.
  Proof.
    iIntros "#Hfn #Hapi !>".
    have Hbody : info_client key api = impl_client_build api by destruct key; done.
    rewrite Hbody. by iApply (wp_forward_nullary with "Hfn").
  Qed.

  Lemma wp_path key client api :
    fntbl_entry client (path_client key api) -∗
    path_api configured key api -∗ path_api configured key client.
  Proof.
    iIntros "#Hfn #Hapi !>" (settings) "Hconfig".
    have Hbody : path_client key api = impl_client_path api by destruct key; done.
    rewrite Hbody. iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hconfig").
  Qed.

  Local Lemma wp_operand op ot (inner : expr) (Φ : val -> iProp Σ) :
    WP inner {{ v, WP UnOp op ot (Val v) {{ Φ }} }} -∗ WP UnOp op ot inner {{ Φ }}.
  Proof.
    iIntros "H". rewrite /wp/wp_expr_wp.
    have -> : coerce_rtexpr (UnOp op ot inner) =
      fill [ExprCtx (UnOpCtx op ot)] (coerce_rtexpr inner) by done.
    iApply wp_bind. by iApply "H".
  Qed.

  Lemma wp_version_initial client api c tail :
    release b = c :: tail ->
    fntbl_entry client (impl_client_version_initial api) -∗
    info_api b address Version api -∗
    WP Call (Val client) [] {{ v, ⌜val_to_Z v u8 = Some c⌝ }}.
  Proof.
    iIntros (Hrelease) "Hfn #Hapi". iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /LValue /=. wps_bind. wp_bind. iApply wp_operand.
    iApply (wp_wand with "Hapi"). iIntros (v) "H".
    iDestruct "H" as (p Hv) "[_ H]". iDestruct "H" as (q _) "Hstring".
    iDestruct (name_byte (p,q) (constant b Version) 0%nat (Nat.le_0_l _)
      with "Hstring") as (a Ha) "[Ha _]". simpl in Ha.
    have Hchar : byte_val a = c by rewrite Ha; apply (version_initial _ _ _ Hrelease).
    simpl. rewrite shift_loc_0.
    iApply (wp_cast_loc _ _ p); first done. iNext.
    iApply (wp_deref with "Ha"); [by right|exact Hv|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "_".
    have Hvalue : val_to_Z [MByte a None] u8 = Some c by rewrite -Hchar.
    rewrite (mem_cast_id_int _ _ _ Hvalue). iApply wps_return. done.
  Qed.

  Lemma wp_compare_platform client compare api p q data :
    fntbl_entry client (impl_client_compare_platform compare api) -∗
    info_api b address Platform api -∗ compare_api compare -∗ name (p,q) data -∗
    WP call_ptr client p {{ v, name (p,q) data ∗
      ⌜val_to_Z v i32 = Some (compare_bytes None (platform b) data)⌝ }}.
  Proof.
    iIntros "Hfn #Hapi #Hcompare Hp". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_wand with "Hapi"). iIntros (v) "H".
    iDestruct "H" as (k Hv) "[_ H]". iDestruct "H" as (frac [Hnz _]) "Hname".
    destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iPoseProof ("Hcompare" $! (k,frac) (p,q) (platform b) data with "Hname Hp") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (z) "H". iDestruct "H" as (n Hz) "(-> & _ & Hp)".
    iApply wps_return. iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp_prefix_initial client api settings :
    fntbl_entry client (impl_client_prefix_initial api) -∗
    path_api configured Prefix api -∗ configured settings -∗
    WP Call (Val client) [] {{ v,
      ⌜val_to_Z v i32 = Some (initial settings Prefix)⌝ ∗ configured settings }}.
  Proof.
    iIntros "Hfn Hapi Hconfig".
    iPoseProof (wp_initial configured Prefix api settings with "Hapi Hconfig") as "Hcall".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (m rest ->) "[Hm Hrest]".
    iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->. simpl.
    iExists (λ v, (m ↦|void*| ∗ ⌜val_to_Z v i32 = Some (initial settings Prefix)⌝ ∗
      configured settings)%I).
    iSplitL "Hm Hcall"; last first.
    { iIntros (v) "(Hm & %Hv & Hconfig)". by iFrame. }
    iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (p Hv) "[Htest H]".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hm"). iIntros (Hm) "Hm".
    wps_bind. iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
    iNext. iIntros (st1) "Hm". rewrite Hcast.
    iApply (wps_if_ptr with "Htest"); first done.
    iDestruct "H" as "[[[-> %Hnone] Hconfig]|H]".
    - rewrite bool_decide_false; last by intros H; apply H.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_return. iFrame "Hconfig". iSplitL "Hm". { iExists v. by iFrame. }
      by rewrite Hnone.
    - iDestruct "H" as (q word [Hnz [Hp Hword]]) "[Hword Hback]".
      rewrite bool_decide_true; last done.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. wps_bind. wp_bind.
      iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
      iNext. iIntros (st2) "Hm". rewrite Hcast.
      iApply (wp_deref with "Hword"); [by right|exact Hv|exact Hp|exact (val_to_Z_length _ _ _ Hword)|].
      iNext. iIntros (st3) "Hword". rewrite (mem_cast_id_int _ _ _ Hword).
      iApply wps_return. iSplitL "Hm". { iExists v. by iFrame. }
      iSplit; first done. iApply ("Hback" with "Hword").
  Qed.
End Clients.
