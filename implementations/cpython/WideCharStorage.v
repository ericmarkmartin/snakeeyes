From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Room UCS4Input UCS4Widen.

Local Open Scope Z_scope.

(* On this target wchar_t is signed int. A Python code point has the
   same canonical bytes at both signed and unsigned widths. *)
Lemma wchar_encoding c : codepoint c -> i2v c i32 = i2v c u32.
Proof.
  intros Hc. unfold codepoint in Hc.
  have Hsigned : c ∈ i32 by change (-2147483648 ≤ c ≤ 2147483647); lia.
  have Hunsigned : c ∈ u32 by change (0 ≤ c ≤ 4294967295); lia.
  rewrite /i2v /val_of_Z (bool_decide_true _ Hsigned) (bool_decide_true _ Hunsigned).
  done.
Qed.

Lemma wchar_bytes s : valid_text s -> units Wide s = units UCS4 s.
Proof.
  intros Hs. induction Hs as [|c s Hc Hs IH]; first done.
  change (i2v c i32 ++ units Wide s = i2v c u32 ++ units UCS4 s).
  by rewrite (wchar_encoding _ Hc) IH.
Qed.

Lemma terminated_valid s : valid_text s -> valid_text (terminated s).
Proof.
  intros Hs. apply Forall_app. split; first done. constructor; [by split|done].
Qed.

Lemma terminated_count s : character_count (terminated s) = character_count s + 1.
Proof. by rewrite /terminated /character_count length_app Nat2Z.inj_add. Qed.

Lemma terminated_fits width s :
  Forall (λ c, c ∈ unit_type width) s ->
  Forall (λ c, c ∈ unit_type width) (terminated s).
Proof.
  intros H. apply Forall_app. split; first done. constructor; last done. by destruct width.
Qed.

Section Storage.
  Context `{!refinedcG Σ}.

  (* This copy may include the terminator itself, so its canonical
     representation is included in the read loan. *)
  Definition wchar_input d width s :=
    (⌜has_layout_loc d (it_layout (unit_type width)) ∧ Forall (λ c, c ∈ unit_type width) s⌝ ∗
      ∃ q, d ↦{q} native_units width (terminated s))%I.

  Lemma wchar_as_ucs d width s :
    wchar_input d width s -∗ ucs_input d width s.
  Proof.
    iIntros "[%H (%q & Hsrc)]". iSplit; first done.
    rewrite /terminated native_split. iDestruct "Hsrc" as "[Hsrc Hzero]".
    iExists q, (native_units width [0]). iFrame. iPureIntro. by destruct width.
  Qed.

  Lemma wchar_prefix d width s xs tail :
    terminated s = xs ++ tail ->
    wchar_input d width s -∗
      ⌜has_layout_loc d (it_layout (unit_type width)) ∧ Forall (λ c, c ∈ unit_type width) xs⌝ ∗
      ∃ q, d ↦{q} native_units width xs ∗
        (d ↦{q} native_units width xs -∗ wchar_input d width s).
  Proof.
    iIntros (Hparts) "[(%Hd & %Hfit) (%q & Hsrc)]".
    have Hxs := terminated_fits _ _ Hfit. rewrite Hparts Forall_app in Hxs.
    iSplit; first by destruct Hxs. rewrite Hparts native_split.
    iDestruct "Hsrc" as "[Hsrc Htail]". iExists q. iFrame "Hsrc".
    iIntros "Hsrc". iSplit; first done. iExists q. rewrite Hparts native_split. by iFrame.
  Qed.

  Lemma wchar_room p cap old xs :
    valid_text xs -> character_count xs ≤ cap ->
    target Wide p cap (Some old) [] -∗
      ucs_room p (length xs) ∗ (p ↦ units Wide xs -∗ target Wide p cap (Some old) xs).
  Proof.
    iIntros (Hvalid Hfits) "Htarget".
    iDestruct (ucs_target _ _ _ _ Hfits with "Htarget") as "[$ Hclose]".
    by rewrite /target (wchar_bytes _ Hvalid).
  Qed.
End Storage.
