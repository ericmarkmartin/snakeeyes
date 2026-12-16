From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ASCIIScanCode.

Local Open Scope string_scope.

Record scan_frame := ScanFrame {
  sc_start : loc; sc_end : loc; sc_dest : loc;
  sc_aligned : loc; sc_word : loc; sc_q : loc;
  sc_value : loc; sc_read : loc; sc_p : loc; sc_to : loc
}.

Definition scan_blocks copy f :=
  let fn := impl_ascii_decode copy in
  let slots := [sc_start f; sc_end f; sc_dest f; sc_aligned f; sc_word f; sc_q f;
    sc_value f; sc_read f; sc_p f; sc_to f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Definition scan_layout f :=
  has_layout_loc (sc_start f) void* ∧ has_layout_loc (sc_end f) void* ∧
  has_layout_loc (sc_dest f) void*.

Ltac scan_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition scan_locals f :=
    (sc_aligned f ↦|void*| ∗ sc_word f ↦|void*| ∗ sc_q f ↦|void*| ∗
     sc_value f ↦|it_layout u64| ∗ sc_read f ↦|it_layout u64| ∗
     sc_p f ↦|void*| ∗ sc_to f ↦|void*|)%I.

  Definition scan_post f (Φ : val -> iProp Σ) v :=
    (sc_start f ↦|void*| ∗ sc_end f ↦|void*| ∗ sc_dest f ↦|void*| ∗
      scan_locals f ∗ Φ v)%I.

  Lemma wp_scan_frame copy api p z q Φ :
    fntbl_entry api (impl_ascii_decode copy) -∗
    (∀ f, ⌜scan_layout f⌝ -∗ sc_start f ↦ val_of_loc p -∗
      sc_end f ↦ val_of_loc z -∗ sc_dest f ↦ val_of_loc q -∗ scan_locals f -∗
      WPs Goto "#0" {{ scan_blocks copy f, scan_post f Φ }}) -∗
    WP Call (Val api) [Val p; Val z; Val q] {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc z; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst.
      inversion Htail as [|c ? other ? Hc Hother]; subst. inversion Hother; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|cursor [|word [|dest [|value [|read [|src [|tmp [|? ?]]]]]]]];
        try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hcursor & Hword & Hdest & Hvalue & Hread & Hsrc & Htmp & _)".
      set f := ScanFrame a b c cursor word dest value read src tmp.
      iExists (scan_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] Ha Hb Hc [$Hcursor $Hword $Hdest $Hvalue $Hread $Hsrc $Htmp]").
        iPureIntro. by repeat split.
      + iIntros (v) "(Ha & Hb & Hc & (Hcursor & Hword & Hdest & Hvalue & Hread &
          Hsrc & Htmp) & HΦ)". rewrite /f /=. by iFrame.
  Qed.
End Frame.
