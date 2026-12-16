From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeRecord UnicodeData
  UCS4Span UCS4Input NativeRoom UnicodeJoinFrame UnicodeJoinSource UnicodeJoinText UnicodeJoinCopy
  UnicodeCopyFrame UnicodeFastCopy UnicodeCopyBytes UnicodeCopyViews UnicodeCopyAt
  UnicodeCopyCases UnicodeCopyWiden.

Local Open Scope Z_scope.

Definition uj_aligned p x :=
  has_layout_loc (ui_payload p x) (it_layout (unit_type (class_width (ui_class x)))).

Lemma cc_source_at r c i :
  cc_cursor r c i = source_at (new_start r c) (class_width c) i.
Proof. by rewrite /source_at unit_offset. Qed.

Lemma uj_native_size x s c :
  uj_text x s -> class_kind c = class_kind (ui_class x) ->
  (ly_size (it_layout (unit_type (class_width c))) * length s)%nat = length (ui_bytes x).
Proof.
  intros [_ [_ Hbytes]] Hw. apply Nat2Z.inj.
  rewrite Hbytes /uj_units native_length Nat2Z.inj_mul unit_scale.
  by rewrite /class_kind in Hw; rewrite Hw.
Qed.

Section Units.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma wp_uj_copy_widen u e links r i p x s c n R :
    uj_text x s -> uj_aligned p x -> class_kind (ui_class x) < class_kind c ->
    cc_entries (uj_copy u) e links x c -∗ uj_source p x -∗
    initialized_record r c n -∗ native_room (cc_cursor r c i) (class_width c) (length s) -∗
    (uj_source p x -∗ initialized_record r c n -∗ cc_cursor r c i ↦ uj_units c s -∗ R) -∗
    uj_copy_at u r i p (ui_count x) R.
  Proof.
    iIntros ([Hcount [Hfit Hbytes]] Halign Hlt)
      "(Hfn & Hworker & #Hkind & Hfrom & Hto & _) Hsrc Hrecord Hroom Hnext".
    iIntros (iv nv Hi Hn). rewrite Hcount in Hn.
    destruct s as [|a s].
    - iApply (wp_fast_empty _ e r iv _ p (i2v 0 i64) 0 nv _ Hi ltac:(done) Hn with "Hfn Hworker").
      iApply ("Hnext" with "Hsrc Hrecord"). by iApply native_room_empty.
    - destruct (cw_choose (class_width (ui_class x)) (class_width c) Hlt) as [route [Hsource Htarget]].
      iDestruct "Hsrc" as "(%Hshape & Hlen & Hstate & Hfields & Hbytes)".
      iPoseProof (cc_source _ _ p _ Hshape with "Hkind Hfrom") as "#Hread".
      iPoseProof (cc_target _ _ r c n with "Hkind Hto") as "#Hwrite".
      iEval (rewrite /class_kind -Hsource) in "Hread".
      iEval (rewrite /class_kind -Htarget) in "Hwrite".
      have Hpos : 0 < character_count (a :: s) by rewrite /character_count /=; lia.
      iApply (wp_fast_widen e route _ r iv i p (i2v 0 i64) 0 nv _ _ (ui_share x)
        (a :: s) _ _ _ Hi ltac:(done) Hn Hpos with "Hfn Hworker Hread Hwrite [Hstate Hfields] Hrecord").
      { by iFrame. }
      rewrite /cw_window source_at_zero Hsource Htarget -cc_source_at.
      iSplit.
      { iPureIntro. split; first done. by apply uj_representable. }
      iEval (rewrite Hbytes) in "Hbytes". iFrame "Hbytes Hroom".
      iIntros "Hbytes Hout [Hstate Hfields] Hrecord".
      iApply ("Hnext" with "[Hlen Hstate Hfields Hbytes] Hrecord Hout").
      rewrite /uj_source Hbytes. by iFrame.
  Qed.

  (* A memcpy suffices when the kinds agree. Otherwise a typed
     conversion of every unit is required, including embedded zeroes. *)
  Lemma wp_uj_copy_units u e links r i p x s c n R :
    uj_text x s -> uj_aligned p x -> class_kind (ui_class x) ≤ class_kind c ->
    n ≤ allocation_limit c -> Z.of_nat i + ui_length x ≤ n ->
    cc_entries (uj_copy u) e links x c -∗ uj_source p x -∗
    initialized_record r c n -∗ native_room (cc_cursor r c i) (class_width c) (length s) -∗
    (uj_source p x -∗ initialized_record r c n -∗ cc_cursor r c i ↦ uj_units c s -∗ R) -∗
    uj_copy_at u r i p (ui_count x) R.
  Proof.
    iIntros (Htext Halign Hle Hlimit Hpart) "Hfn Hsrc Hrecord Hroom Hnext".
    destruct (Z.eq_dec (class_kind c) (class_kind (ui_class x))) as [Hw|Hne].
    - iDestruct "Hroom" as "(_ & %old & %Hlen & Hold)".
      rewrite (uj_native_size _ _ c Htext Hw) in Hlen.
      iApply (wp_uj_copy_same u e links r i p x c n old _ Hw Hlimit Hpart Hlen
        with "Hfn Hsrc Hrecord Hold").
      destruct Htext as [_ [_ Hbytes]]. by rewrite Hbytes -(uj_units_same _ _ _ Hw).
    - by iApply (wp_uj_copy_widen u e links r i p x s c n R Htext Halign ltac:(lia)
        with "Hfn Hsrc Hrecord Hroom Hnext").
  Qed.
End Units.
