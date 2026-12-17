From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FrameScopes Evaluation Compilation ExpressionRun.
From SnakeEyes.CAPI Require Import Unary Stack Forward WithTemporary Reference AsciiConversion Evaluation Compilation CompilerModes ExpressionRun.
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

  Lemma wp_run_body client make evaluate drop p q h Φ :
    fntbl_entry client (impl_client_run evaluate make drop) -∗
    WP call_compile make (p,q,i2v 258 i32) {{ temporary_steps
      (λ code,call_eval evaluate (code,h,NULL_loc)) drop Φ }} -∗
    WP Call (Val client) [Val p.1; Val q.1; Val h] {{ Φ }}.
  Proof.
    iIntros "Hfn Hstart".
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
        Φ r)%I).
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
      iApply (wps_choose_pointer (λ code,call_eval evaluate (code,h,NULL_loc))
        drop Φ with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Hd with "Hd") as "Hd".
        iFrame "Hs Hf Hd Hv Hc". iApply "Hnull". iPureIntro. apply val_to_of_loc.
      + iIntros (code Hc) "Hc Heval".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
        iApply (wp_ptr_local with "Hd"); first done. iIntros "Hd". iApply @wp_value.
        iDestruct (forget_pointer _ _ Hd with "Hd") as "Hd".
        iApply (wp_wand with "Heval"). iIntros (r) "Hsaved".
        iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
        iIntros "Hc Hv Hpost". by iFrame.
  Qed.

  Lemma wp_run_dispatch model valid client make evaluate drop p q h a g w :
    ready model valid a g w ->
    fntbl_entry client (impl_client_run evaluate make drop) -∗
    make_api model runtime owned make -∗ evaluate_api model valid runtime receiver owned evaluate -∗
    decref_spec runtime owned (release_code model) drop -∗ loan receiver owned -∗
    name p a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime w None -∗
    WP Call (Val client) [Val p.1; Val q.1; Val h] {{
      ExpressionRun.post model runtime receiver owned p q h a g w }}.
  Proof.
    iIntros (Hready) "Hfn Hmake Heval Hdrop Hloan Hp Hq Hg Hw".
    iApply (wp_run_body client make evaluate drop p q h with "Hfn").
    by iApply (wp_start model valid runtime receiver owned make evaluate drop p q h a g w Hready
      with "Hmake Heval Hdrop Hloan Hp Hq Hg Hw").
  Qed.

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
    iPoseProof (make_projection m runtime owned make with "Hmake") as "Hmake".
    iPoseProof (evaluate_projection m runtime receiver owned evaluate with "Heval") as "Heval".
    by iApply (wp_run_dispatch (ExpressionRun.project m) (valid_defaults ev)
      client make evaluate drop p q h (source,filename) g w
      (proj2 (ready_exact m _ _ _ _) Hready) with "Hfn Hmake Heval Hdrop Hloan Hp Hq Hg Hw").
  Qed.
End Clients.
