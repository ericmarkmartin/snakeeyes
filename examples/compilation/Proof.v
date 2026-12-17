From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FrameScopes Evaluation Compilation.
From SnakeEyes.CAPI Require Import Unary Stack Forward Reference AsciiConversion Evaluation Compilation CompilerModes.
From SnakeEyes.Examples.Compilation Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W A O E T : Type}.
  Variable m : compiler W A O E T.
  Let ev := evaluator_model m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Lemma wp_compile_modes f client api :
    fntbl_entry client (impl_client_compile api) -∗
    compact f runtime owned api -∗ compact f runtime owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v kind Hv) "!>". iIntros ([p q] a w) "Ha Hw".
    iPoseProof ("Hapi" $! v kind with "[//]") as "#Hmode".
    iPoseProof ("Hmode" $! (p,q) a w with "Ha Hw") as "Hcall".
    destruct Hv as (n & Hn & _).
    iApply (wp_forward [("source", PtrOp); ("filename", PtrOp); ("start", IntOp i32)]
      client api [val_of_loc p.1; val_of_loc q.1; v] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_compile client api :
    fntbl_entry client (impl_client_compile api) -∗
    compile_api m runtime owned api -∗ compile_api m runtime owned client.
  Proof. rewrite !compile_equiv. apply wp_compile_modes. Qed.

  Local Notation post := (completed m runtime receiver owned).

  Lemma wp_run client make evaluate drop p q h source filename g w :
    globals_ready m source filename g w ->
    fntbl_entry client (impl_client_run evaluate make drop) -∗
    compile_api m runtime owned make -∗ eval_api ev runtime receiver owned evaluate -∗
    decref_spec runtime owned (release (frames ev)) drop -∗ loan receiver owned -∗
    name p source -∗ name q filename -∗ receiver h g -∗ runtime w None -∗
    WP Call (Val client) [Val p.1; Val q.1; Val h] {{ post p q h source filename g w }}.
  Proof.
    iIntros (Hready) "Hfn Hmake Heval Hdrop Hloan Hp Hq Hg Hw".
    iPoseProof (wp_expression m runtime receiver owned make evaluate drop p q h source filename
      g w Hready with "Hmake Heval Hdrop Hloan Hp Hq Hg Hw") as "Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc p.1; val_of_loc q.1; val_of_loc h] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (v rest ->) "[Hv Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (c tail ->) "[Hc Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|s ? t1 ? Hs H1]; subst.
      inversion H1 as [|f ? t2 ? Hf H2]; subst.
      inversion H2 as [|d ? t3 ? Hd H3]; subst. inversion H3; subst.
      simpl. iDestruct "Hargs" as "(Hs & Hf & Hd & _)".
      iExists (λ r, (s ↦|void*| ∗ f ↦|void*| ∗ d ↦|void*| ∗ v ↦|void*| ∗ c ↦|void*| ∗
        post p q h source filename g w r)%I).
      iSplitL "Hs Hf Hd Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hf & Hd & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Hs"); first done. iIntros "Hs".
      iApply (wp_ptr_local with "Hf"); first done. iIntros "Hf". iApply @wp_value.
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iDestruct (forget_pointer _ _ Hf with "Hf") as "Hf".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iDestruct "H" as (code Hz) "[Htest H]".
      have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id z PtrOp by intros st'; rewrite /mem_cast /= Hz.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
      wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
      iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hnull]|[%Hnz Heval]]".
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Hd with "Hd") as "Hd".
        iFrame "Hs Hf Hd Hv Hnull". iExists z. by iFrame.
      + rewrite bool_decide_true; last by intros ->.
        destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
        iApply (wp_ptr_local with "Hd"); first done. iIntros "Hd". iApply @wp_value.
        iDestruct (forget_pointer _ _ Hd with "Hd") as "Hd".
        iApply (wp_wand with "Heval"). iIntros (r) "[%Hr Hdrop]". destruct Hr as [obj Hr].
        have Hlen : has_layout_val r void* by apply val_to_loc_length; eauto.
        have Hmem : mem_cast_id r PtrOp by intros st'; rewrite /mem_cast /= Hr.
        iApply (wps_store _ _ _ PtrOp _ _ Hlen with "Hv"). iIntros (Hv) "Hv".
        wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
        iApply (wp_wand with "Hdrop"). iIntros (u) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_deref with "Hv"); [by right|apply val_to_of_loc|exact Hv|exact Hlen|].
        iNext. iIntros (st2) "Hv". rewrite Hmem. iApply wps_return.
        iFrame "Hs Hf Hd Hc Hpost". iExists r. by iFrame.
  Qed.
End Clients.
