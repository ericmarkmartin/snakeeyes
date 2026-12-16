From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import IntegerCell UnicodeClass UnicodeFlags UnicodeState
  UnicodeData UnicodeJoinSource UnicodeJoinText UnicodeInplaceSlot.

Local Open Scope Z_scope.

(* The subtype constructor copies the original kind and ASCII bit,
   clears the compact, static and interning bits and stores the data
   pointer separately. The class describes the eventual copy. *)
Definition us_bits c := state_code 0 (class_kind c) false (class_ascii c) false.

Definition us_input c s d :=
  UJInput (length s) c (us_bits c) (IndirectData d) 1%Qp (uj_units c s).

Section Source.
  Context `{!refinedcG Σ}.

  Definition us_state p c := integer_field (p +ₗ 32) u8 (us_bits c).
  Definition us_view p c d := (uin_slot p d ∗ us_state p c)%I.

  Definition us_text p c s d :=
    (⌜uj_fits c s⌝ ∗ us_view p c d ∗ integer_field (p +ₗ 16) i64 (character_count s) ∗
      d ↦ uj_units c s)%I.

  Lemma us_state_access p c :
    ⊢ state_access p (us_bits c) (us_state p c).
  Proof.
    iIntros "!> (%Ha & %v & %Hv & Hbyte)".
    iExists 1%Qp, v. iFrame. iSplit; first done.
    iIntros "Hbyte". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma us_view_access p c d :
    ⊢ state_access p (us_bits c) (us_view p c d).
  Proof.
    iIntros "!> [Hslot Hstate]".
    iDestruct (us_state_access with "Hstate") as "(%q & %v & %Hv & Hbyte & Hclose)".
    iExists q, v. iFrame. iSplit; first done. iIntros "Hbyte".
    iDestruct ("Hclose" with "Hbyte") as "Hstate". by iFrame.
  Qed.

  Lemma us_text_access p c s d :
    ⊢ state_access p (us_bits c) (us_text p c s d).
  Proof.
    iIntros "!> (%Hfit & Hview & Hrest)".
    iDestruct (us_view_access with "Hview") as "(%q & %v & %Hv & Hbyte & Hclose)".
    iExists q, v. iFrame. iSplit; first done. iIntros "Hbyte".
    iDestruct ("Hclose" with "Hbyte") as "Hview". by iFrame.
  Qed.
End Source.
