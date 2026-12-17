From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UnicodeClass
  UnicodeMaximum UnicodeUnitsCode UnicodeScanClass.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition us_body w :=
  match w with
  | Scan16 => impl_ucs2lib_find_max_char
  | Scan32 => impl_ucs4lib_find_max_char
  end.

Lemma us_layout w :
  f_local_vars (us_body w) =
    [("max_char_limit", it_layout u32); ("max_char", it_layout u32);
     ("mask", it_layout u32); ("bits", it_layout (unit_type (us_width w)));
     ("mask_limit", it_layout u32); ("p", void*); ("unrolled_end", void*); ("n", it_layout i64)].
Proof. by destruct w. Qed.

Record us_frame := USFrame {
  sf_begin : loc; sf_end : loc; sf_limit : loc; sf_char : loc; sf_mask : loc;
  sf_bits : loc; sf_last : loc; sf_p : loc; sf_until : loc; sf_n : loc
}.

Definition us_blocks w f :=
  indexed_blocks (us_body w) "begin" "end" (sf_begin f) (sf_end f)
    [sf_limit f; sf_char f; sf_mask f; sf_bits f; sf_last f; sf_p f; sf_until f; sf_n f].

Definition us_bound f (group : bool) := if group then sf_until f else sf_end f.
Definition us_test (group : bool) := if group then "#1" else "#4".
Definition us_step (group : bool) := if group then "#2" else "#5".
Definition us_exit (group : bool) := if group then "#3" else "#6".
Definition us_again w (group : bool) :=
  match w with
  | Scan16 => if group then "__cerb_continue2" else "__cerb_continue3"
  | Scan32 => if group then "__cerb_continue4" else "__cerb_continue5"
  end.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition us_free w f :=
    (sf_limit f ↦|it_layout u32| ∗ sf_char f ↦|it_layout u32| ∗
      sf_mask f ↦|it_layout u32| ∗ sf_bits f ↦|it_layout (unit_type (us_width w))| ∗
      sf_last f ↦|it_layout u32|)%I.

  Definition us_state w f c :=
    (integer_field (sf_limit f) u32 (class_limit (us_ceiling w)) ∗
      integer_field (sf_char f) u32 (class_limit c) ∗
      integer_field (sf_mask f) u32 (us_mask c) ∗ sf_bits f ↦|it_layout (unit_type (us_width w))| ∗
      integer_field (sf_last f) u32 (us_last_mask w))%I.

  Definition us_post w f Φ v :=
    (sf_begin f ↦|void*| ∗ sf_end f ↦|void*| ∗ us_free w f ∗ sf_p f ↦|void*| ∗
      sf_until f ↦|void*| ∗ sf_n f ↦|it_layout i64| ∗ Φ v)%I.

  Lemma us_state_free w f c :
    us_state w f c -∗ us_free w f.
  Proof.
    iIntros "(Hlimit & Hchar & Hmask & Hbits & Hlast)".
    iDestruct (forget_integer with "Hlimit") as "Hlimit".
    iDestruct (forget_integer with "Hchar") as "Hchar".
    iDestruct (forget_integer with "Hmask") as "Hmask".
    iDestruct (forget_integer with "Hlast") as "Hlast". by iFrame.
  Qed.

  Lemma wp_us_frame w api d z Φ :
    fntbl_entry api (us_body w) -∗
    (∀ f, pointer_word (sf_begin f) d -∗ pointer_word (sf_end f) z -∗
      us_free w f -∗ sf_p f ↦|void*| -∗ sf_until f ↦|void*| -∗ sf_n f ↦|it_layout i64| -∗
      WPs Goto "#0" {{ us_blocks w f, us_post w f Φ }}) -∗
    WP call_pair api d z {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_pair_frame (us_body w) "begin" "end" with "Hfn"); [by destruct w|by destruct w|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    have Hcount : length locals = 8%nat by rewrite Hlen us_layout.
    destruct locals as [|l [|c [|m [|x [|u [|p [|z' [|n [|? ?]]]]]]]]]; try discriminate.
    set f := USFrame a b l c m x u p z' n.
    iAssert (us_free w f ∗ sf_p f ↦|void*| ∗ sf_until f ↦|void*| ∗ sf_n f ↦|it_layout i64|)%I
      with "[Hlocals]" as "(Hfree & Hp & Hz & Hn)".
    { iEval (rewrite /indexed_locals us_layout /=) in "Hlocals".
      iDestruct "Hlocals" as "(Hl & Hc & Hm & Hx & Hu & Hp & Hz & Hn & _)". by iFrame. }
    iPoseProof ("Hbody" $! f with "[$Ha] [$Hb] Hfree Hp Hz Hn") as "Hrun"; [done|done|].
    iApply (wps_wand with "Hrun").
    iIntros (v) "(Ha & Hb & (Hl & Hc & Hm & Hx & Hu) & Hp & Hz & Hn & Hout)".
    rewrite /pair_post /indexed_locals us_layout /=. by iFrame.
  Qed.
End Frame.
