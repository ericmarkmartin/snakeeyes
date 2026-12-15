From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Status Stack Branch.
From SnakeEyes.CPython Require Import Thread GCInterpreter GCLinkFields GCLinkControls
  GCControlCode GCControlState.

Local Open Scope string_scope.

Record collect_env := CollectEnv {
  save_error : loc;
  restore_error : loc;
  collect_main : loc;
}.

Definition collect_body e d :=
  impl_PyGC_Collect (save_error d) (restore_error d) (current_thread e) (collect_main d).

Record collect_frame := CollectFrame {
  thread_slot : loc;
  state_slot : loc;
  number_slot : loc;
  exception_slot : loc;
}.

Definition collect_blocks e d f :=
  subst_stmt [("tstate", val_of_loc (thread_slot f)); ("gcstate", val_of_loc (state_slot f));
    ("n", val_of_loc (number_slot f)); ("exc", val_of_loc (exception_slot f))]
      <$> f_code (collect_body e d).

Ltac collect_jump :=
  iApply wps_goto;
    [rewrite /collect_blocks lookup_fmap /collect_body; cbn [impl_PyGC_Collect f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition collect_post f Φ v : iProp Σ :=
    (thread_slot f ↦|void*| ∗ state_slot f ↦|void*| ∗ number_slot f ↦|it_layout i64| ∗
      exception_slot f ↦|void*| ∗ Φ v)%I.

  Lemma wp_collect_frame e d api Φ :
    fntbl_entry api (collect_body e d) -∗
    (∀ f, thread_slot f ↦|void*| -∗ state_slot f ↦|void*| -∗
       number_slot f ↦|it_layout i64| -∗ exception_slot f ↦|void*| -∗
       WPs Goto "#0" {{ collect_blocks e d f, collect_post f Φ }}) -∗
    WP Call (Val api) [] {{ Φ }}.
  Proof.
    iIntros "Hfn Hnext".
    iApply (wp_call (val_of_loc api) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|a [|b [|n [|x [|? ?]]]]]; try discriminate. simpl.
    iDestruct "Hlocals" as "(Ha & Hb & Hn & Hx & _)".
    set f := CollectFrame a b n x. iExists (collect_post f Φ). iSplitL.
    - by iApply ("Hnext" $! f with "Ha Hb Hn Hx").
    - iIntros (v) "(Ha & Hb & Hn & Hx & Hpost)". by iFrame.
  Qed.

  Definition collect_branch e d t (on : bool) Φ : iProp Σ :=
    if on then
      (∀ f, ⌜has_layout_loc (thread_slot f) void*⌝ -∗
        thread_slot f ↦ val_of_loc t -∗ state_slot f ↦|void*| -∗
        number_slot f ↦|it_layout i64| -∗ exception_slot f ↦|void*| -∗
        WPs Goto "#1" {{ collect_blocks e d f, collect_post f Φ }})%I
    else Φ (i2v 0 i64).

  (* When disabled the function returns before it even saves the
     exception. It only calls the current-thread helper. *)
  Lemma wp_collect_guard e d api t interp on Φ :
    fntbl_entry api (collect_body e d) -∗
    fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)) -∗
    gc_context e t interp -∗ switch_cell interp on -∗
    (gc_context e t interp -∗ switch_cell interp on -∗ collect_branch e d t on Φ) -∗
    WP Call (Val api) [] {{ Φ }}.
  Proof.
    iIntros "Hfn Hget (#Hb & Htls & Hfield) Henabled Hnext".
    iPoseProof (gc_thread_get _ _ t with "Hget") as "#Hthread".
    iPoseProof (control_bounds with "Hb") as "#Hgc".
    iApply (wp_collect_frame with "Hfn"). iIntros (f) "Ht Hs Hn Hx".
    collect_jump. iApply (wps_get_thread _ _ _ tt None with "Hthread Htls Ht").
    iIntros (Ht) "Ht Htls". wps_bind.
    iPoseProof (read_gc_state _ _ _ Ht with "Hb") as "#Haddr".
    iApply ("Haddr" with "[$Ht $Hfield]"). iIntros "[Ht Hfield]".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hs". wps_bind. iApply wp_right_operand.
    iPoseProof (read_enabled _ _ Hs with "Hgc") as "#Hread".
    iApply (wp_signed_cell with "Hread Hs Henabled"). iIntros (v Hv) "Hs Henabled".
    iApply (wp_int_eq _ _ _ 0 (bool_code on)); [done|done|]. iNext.
    iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
    iPoseProof ("Hnext" with "[$Hb $Htls $Hfield] Henabled") as "Hbranch".
    destruct on.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. collect_jump.
      by iApply ("Hbranch" with "[] Ht Hs Hn Hx").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. collect_jump. wps_bind.
      iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht". by iFrame.
  Qed.
End Frame.
