From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import WideCharCode ReserveCells IntegerCell.

Local Open Scope string_scope.

Record wide_env := WideEnv {
  wc_data : loc; wc_memcpy : loc; wc_copy : loc; wc_length : loc;
  wc_file : loc; wc_wrong : loc; wc_feature : loc; wc_type : loc; wc_bad : loc;
  wc_value : loc; wc_embedded : loc; wc_nomemory : loc; wc_set : loc;
  wc_free : loc; wc_malloc : loc; wc_strlen : loc
}.

Definition wide_worker e := impl_unicode_copy_as_widechar (wc_data e) (wc_memcpy e).

Definition wide_transfer (api h p : loc) (v : val) :=
  Call (Val api) [Val h; Val p; Val v].

Record wide_frame := WideFrame {
  wf_text : loc; wf_dst : loc; wf_n : loc;
  wf_short_n : loc; wf_short : loc; wf_byte : loc; wf_byte_n : loc
}.

Definition wide_blocks e f :=
  let fn := wide_worker e in
  let slots := [wf_text f; wf_dst f; wf_n f; wf_short_n f; wf_short f;
    wf_byte f; wf_byte_n f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Definition wf_cursor f (byte : bool) := if byte then wf_byte f else wf_short f.
Definition wf_saved f (byte : bool) := if byte then wf_byte_n f else wf_short_n f.

Ltac wide_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition wide_space f b := (wf_cursor f b ↦|void*| ∗ wf_saved f b ↦|it_layout i64|)%I.

  Definition wide_post f (Φ : val -> iProp Σ) r :=
    (wf_text f ↦|void*| ∗ wf_dst f ↦|void*| ∗ wf_n f ↦|it_layout i64| ∗
     wide_space f true ∗ wide_space f false ∗ Φ r)%I.

  Definition wide_args f h p n :=
    (pointer_word (wf_text f) h ∗ pointer_word (wf_dst f) p ∗ integer_field (wf_n f) i64 n)%I.

  Lemma wp_wide_frame e h p v n Φ :
    val_to_Z v i64 = Some n -> fntbl_entry (wc_copy e) (wide_worker e) -∗
    (∀ f, wide_args f h p n -∗ wide_space f true -∗ wide_space f false -∗
      WPs Goto "#0" {{ wide_blocks e f, wide_post f Φ }}) -∗
    WP wide_transfer (wc_copy e) h p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc (wc_copy e)) [val_of_loc h; val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? rem ? Hb Hrem]; subst.
      inversion Hrem as [|c ? next ? Hc Hnext]; subst. inversion Hnext; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|k [|x [|y [|j [|? ?]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "(Hk & Hx & Hy & Hj & _)".
      set f := WideFrame a b c k x y j. iExists (wide_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[Ha Hb Hc] [$Hy $Hj] [$Hx $Hk]").
        iSplitL "Ha"; first by iFrame. iSplitL "Hb"; first by iFrame.
        iSplit; first done. iExists v. by iFrame.
      + iIntros (r) "(Ha & Hb & Hc & [Hy Hj] & [Hx Hk] & HΦ)".
        rewrite /f /=. by iFrame.
  Qed.
End Frame.
