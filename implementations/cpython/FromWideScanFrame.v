From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell FromWideCode FromWideWord.

Local Open Scope string_scope.

Record from_wide_env := FromWideEnv {
  fw_file : loc; fw_data : loc; fw_new : loc; fw_bad : loc; fw_unreachable : loc;
  fw_max : loc; fw_latin : loc; fw_memcpy : loc; fw_kind : loc; fw_empty : loc;
  fw_result : loc; fw_size : loc; fw_value : loc; fw_format : loc; fw_report : loc
}.

Definition fw_scanner e r :=
  match r with
  | WideCast => impl_find_maxchar_surrogates
  | WideWord => impl_snakeeyes_find_maxchar_words
  end (fw_value e) (fw_format e) (fw_report e).

Definition fw_export e r :=
  match r with
  | WideCast => impl_PyUnicode_FromWideChar
      (fw_file e) (fw_data e) (fw_new e) (fw_bad e) (fw_unreachable e)
      (fw_max e) (fw_latin e) (fw_memcpy e) (fw_kind e) (fw_empty e) (fw_result e) (fw_size e)
  | WideWord => impl_snakeeyes_from_wide_words
      (fw_file e) (fw_data e) (fw_new e) (fw_bad e) (fw_unreachable e)
      (fw_latin e) (fw_memcpy e) (fw_max e) (fw_kind e) (fw_empty e) (fw_result e) (fw_size e)
  end.

Record max_frame := MaxFrame {
  mf_begin : loc; mf_end : loc; mf_peak : loc; mf_pairs : loc; mf_ch : loc; mf_iter : loc
}.

Definition mf_blocks e r f :=
  let fn := fw_scanner e r in
  let slots := [mf_begin f; mf_end f; mf_peak f; mf_pairs f; mf_ch f; mf_iter f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Definition fw_scan (api p limit m n : loc) := Call (Val api) [Val p; Val limit; Val m; Val n].

Section ScanFrame.
  Context `{!refinedcG Σ}.

  Definition mf_post f (Φ : val -> iProp Σ) v :=
    (mf_begin f ↦|void*| ∗ mf_end f ↦|void*| ∗ mf_peak f ↦|void*| ∗
      mf_pairs f ↦|void*| ∗ mf_ch f ↦|it_layout u32| ∗ mf_iter f ↦|void*| ∗ Φ v)%I.

  Definition mf_args f p limit m n :=
    (pointer_word (mf_begin f) p ∗ pointer_word (mf_end f) limit ∗
     pointer_word (mf_peak f) m ∗ pointer_word (mf_pairs f) n ∗
     mf_ch f ↦|it_layout u32| ∗ mf_iter f ↦|void*|)%I.

  Lemma wp_max_frame e r p limit m n Φ :
    fntbl_entry (fw_max e) (fw_scanner e r) -∗
    (∀ f, mf_args f p limit m n -∗
      WPs Goto "#0" {{ mf_blocks e r f, mf_post f Φ }}) -∗
    WP fw_scan (fw_max e) p limit m n {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc (fw_max e)) [val_of_loc p; val_of_loc limit;
      val_of_loc m; val_of_loc n] with "Hfn").
    - apply val_to_of_loc.
    - by destruct r; repeat (constructor; first apply val_of_loc_n_length); constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      have Heq : (f_args (fw_scanner e r)).*2 = [void*; void*; void*; void*] by destruct r.
      rewrite Heq in Hlayout.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? rem ? Hb Hrem]; subst.
      inversion Hrem as [|c ? next ? Hc Hnext]; subst.
      inversion Hnext as [|d ? last ? Hd Hlast]; subst. inversion Hlast; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      have Hslots : f_local_vars (fw_scanner e r) = [("ch", it_layout u32); ("iter", void*)]
        by destruct r.
      rewrite Hslots in Hlen. destruct locals as [|x [|y [|? ?]]]; try discriminate.
      set f := MaxFrame a b c d x y. iExists (mf_post f Φ). iSplitL.
      + iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)".
        iEval (rewrite Hslots) in "Hlocals". iDestruct "Hlocals" as "(Hx & Hy & _)".
        destruct r; iApply ("Hbody" $! f with "[-]"); rewrite /mf_args /f /=;
          iFrame; by repeat iSplit.
      + iIntros (v) "(Ha & Hb & Hc & Hd & Hx & Hy & HΦ)". destruct r; rewrite /f /=; by iFrame.
  Qed.
End ScanFrame.
