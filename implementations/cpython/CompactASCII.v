From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeInline UnicodeData UnicodeHeader
  ASCIIPrefix ASCIIBuffer ASCIIStorage ASCIIBuild UTF8Frame UTF8Allocation CreatedText.

Local Open Scope Z_scope.

Lemma ascii_alignment p : word_aligned p -> word_aligned (inline_data p true).
Proof.
  rewrite inline_address /word_aligned. change (p.2 mod 8 = 0 -> (p.2 + 40) mod 8 = 0).
  intros H. by rewrite Z.add_mod // H.
Qed.

Section Cell.
  Context `{!refinedcG Σ}.
  Implicit Types (S : loc -> iProp Σ).

  (* The destination consists of exactly the requested number of bytes.
     A trailing NUL and the rest of the record can be framed separately. *)
  Definition ascii_storage data S u :=
    (∃ old, ⌜word_aligned u ∧ length old = length data⌝ ∗
      compact_header u 1 true ∗ inline_data u true ↦ old ∗
      (compact_header u 1 true -∗ ascii_content (inline_data u true) data -∗ S u))%I.

  Lemma ascii_storage_target e links p data S u :
    data_entries (uw_data e) links (CompactData true) -∗
    ascii_storage data S u -∗ ascii_target e p data S u.
  Proof.
    iIntros "Hentries Hstorage".
    iDestruct "Hstorage" as (old [Haligned Hlen]) "(Hheader & Hold & Hpublish)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hold") as "#Hbound".
    iPoseProof (wp_unicode_inline with "Hentries Hheader Hbound") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (d) "[%Heq Hheader]".
    iExists (inline_data u true), old. iFrame "Hold".
    iSplit; first by iPureIntro; split; [done|split; [intros _; by apply ascii_alignment|done]].
    by iApply ("Hpublish" with "Hheader").
  Qed.
End Cell.

Section Allocation.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation support := (storage_support model runtime owned).

  Definition compact_support e links copy rt p iv data w :=
    match data with
    | [] | [_] => support e copy rt p iv data w
    | _ =>
      (scan_entries e copy p ∗ data_entries (uw_data e) links (CompactData true) ∗
        (runtime w None -∗ WP new_ascii e iv {{
          ascii_space (unavailable_text model runtime data w)
            (ascii_storage data (created_text model runtime owned data w)) }}))%I
    end.

  Theorem compact_storage_support e links copy rt p iv data w :
    compact_support e links copy rt p iv data w -∗ support e copy rt p iv data w.
  Proof.
    destruct data as [|a [|b tl]]; [by iIntros|by iIntros|].
    iIntros "($ & Hentries & Halloc) Hw".
    iApply (wp_wand with "(Halloc Hw)"). iIntros (v) "[Hfail|Hok]"; first by iLeft.
    iRight. iDestruct "Hok" as (u Hu) "[Htest Hstorage]".
    iExists u. iFrame "Htest". iSplit; first done.
    by iApply (ascii_storage_target with "Hentries Hstorage").
  Qed.
End Allocation.
