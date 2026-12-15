From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import Fields Probe GivenCode GivenFields.

Local Open Scope string_scope.

Record given_frame := GivenFrame {
  error_arg : loc;
  target_arg : loc;
  item_index : loc;
  item_count : loc;
}.

Definition given_layout frame :=
  has_layout_loc (error_arg frame) void* /\ has_layout_loc (target_arg frame) void*.

Definition given_frame_blocks fn frame :=
  subst_stmt [("err", val_of_loc (error_arg frame)); ("exc", val_of_loc (target_arg frame));
              ("i", val_of_loc (item_index frame)); ("n", val_of_loc (item_count frame))]
    <$> f_code fn.

Definition given_blocks env f := given_frame_blocks (given_body env f).

Ltac given_jump :=
  iApply wps_goto;
    [rewrite /given_blocks /given_frame_blocks lookup_fmap /given_body /impl_PyErr_GivenExceptionMatches;
     cbn [f_code]; repeat (rewrite lookup_insert_ne; last by discriminate);
     rewrite lookup_insert; done
    |iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition given_args frame p q : iProp Σ :=
    (error_arg frame ↦ val_of_loc p ∗ target_arg frame ↦ val_of_loc q)%I.

  Definition given_locals frame : iProp Σ :=
    (item_index frame ↦|it_layout i64| ∗ item_count frame ↦|it_layout i64|)%I.

  Definition given_post frame (Φ : val -> iProp Σ) v : iProp Σ :=
    (error_arg frame ↦|void*| ∗ target_arg frame ↦|void*| ∗ given_locals frame ∗ Φ v)%I.

  Lemma given_done frame p q Φ v :
    given_layout frame -> given_args frame p q -∗ given_locals frame -∗ Φ v -∗
    given_post frame Φ v.
  Proof.
    iIntros ([Ha Hb]) "[Ha Hb] Hlocals HΦ". iFrame "Hlocals HΦ".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.

  Lemma wp_given_frame fn f p q (Φ : val -> iProp Σ) :
    f_args fn = [("err", void*); ("exc", void*)] ->
    f_local_vars fn = [("i", it_layout i64); ("n", it_layout i64)] -> f_init fn = "#0" ->
    fntbl_entry f fn -∗
    ▷ (∀ frame, ⌜given_layout frame⌝ -∗ given_args frame p q -∗ given_locals frame -∗
       WPs Goto "#0" {{ given_frame_blocks fn frame, given_post frame Φ }}) -∗
    WP call_pair f p q {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc f) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|n [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hi & Hn & _)".
      set frame := GivenFrame a b i n.
      iExists (given_post frame Φ). iSplitL.
      + iApply ("Hbody" $! frame with "[] [$Ha $Hb] [$Hi $Hn]"). iPureIntro. by constructor.
      + iIntros (v) "(Ha & Hb & (Hi & Hn) & HΦ)". by iFrame.
  Qed.
  (* Calling a non-null object pair tests the tuple flag of the target.
     The call step guards recursion on a tuple's children. *)
  Lemma wp_given_enter env f p q R tuple (Φ : val -> iProp Σ) :
    fntbl_entry f (given_body env f) -∗ given_checks env -∗
    loc_in_bounds p 0 -∗ header_bit R q 26 tuple -∗ R -∗
    ▷ (∀ frame, ⌜given_layout frame⌝ -∗ given_args frame p q -∗ given_locals frame -∗ R -∗
       WPs Goto (if tuple then "#9" else "#16")
       {{ given_blocks env f frame, given_post frame Φ }}) -∗
    WP call_pair f p q {{ Φ }}.
  Proof.
    iIntros "Hfn #Hchecks #Hp #Htuple HR Hbranch".
    iDestruct (header_bounds with "Htuple HR") as "#Hq".
    iApply (wp_given_frame with "Hfn"); [done|done|done|iNext].
    iIntros ([a b i n] [Ha Hb]) "[Ha Hb] Hlocals". simpl in Ha, Hb.
    given_jump. wps_bind.
    iPoseProof (read_null_pair a p b q Ha Hb with "Hp Hq") as "#Htest".
    iApply ("Htest" with "[$Ha $Hb]"). iIntros (v Hv) "[Ha Hb]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    given_jump. given_jump.
    wps_bind. iPoseProof (read_header_bit _ _ b q 26 tuple ltac:(done) ltac:(done) ltac:(done) Hb
      with "Hchecks Htuple") as "#Hread".
    iApply ("Hread" with "[$Hb $HR]"). iIntros (u Hu) "[Hb HR]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    destruct tuple; iApply ("Hbranch" $! (GivenFrame a b i n) with "[] [$Ha $Hb] Hlocals HR"); iPureIntro; by constructor.
  Qed.
End Dispatch.
