From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import BufferStorage Immortal GCHeader ObjectBlank IntegerCell
  ReserveCells UnicodeClass UnicodeExtent UnicodeRecord UnicodeMemory UnicodeJoinText
  UnicodeCopyWriter UnicodeDropCached.

Local Open Scope Z_scope.

Section Blank.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition uw_shell p c s :=
    (⌜has_layout_loc p void*⌝ ∗
     token ObjectDomain p (record_bytes c (character_count s)) ∗
     byte_block (p +ₗ 33) 7 ∗ new_start p c ↦ uj_units c s)%I.

  Lemma uw_blank p c n k bytes :
    class_ascii c = false ->
    uw_stale p c n k bytes -∗ blank_record p c n.
  Proof.
    iIntros (Ha) "((Hlen & Hhash & Hstate) & Hz & (#Hb & Hsize & Hptr))".
    iDestruct (forget_integer with "Hlen") as "Hlen".
    iDestruct (forget_integer with "Hhash") as "Hhash".
    iDestruct (forget_integer with "Hstate") as "Hstate".
    iDestruct (canonical_zero_field with "Hz") as "Hz".
    iDestruct (forget_integer with "Hz") as "Hz".
    iDestruct (forget_integer with "Hsize") as "Hsize".
    iDestruct (forget_word with "Hptr") as "Hptr".
    rewrite /blank_record /blank_trailer /new_extent Ha. by iFrame "Hb ∗".
  Qed.

  (* The stale pointer does not need to be cleared or dereferenced.
     All its bytes become part of the raw header passed to tp_free. *)
  Lemma uw_reclaim p t c s k bytes :
    class_ascii c = false ->
    full_count p 0 1 -∗ type_word p t -∗ uw_shell p c s -∗
    uw_stale p c (character_count s) k bytes -∗ raw_unicode token p c (character_count s).
  Proof.
    iIntros (Ha) "Hcount Htype (%Hp & Htoken & Hpad & Hdata) Hstale".
    rewrite (split_raw_unicode token p c (character_count s) ltac:(rewrite /character_count; lia)).
    iSplitL "Hcount"; first by iApply (close_count_space with "Hcount").
    iSplitL "Htype"; first by iApply (close_type_space with "Htype").
    iSplitL "Hstale"; first by iApply (uw_blank with "Hstale").
    rewrite /new_shell /new_payload. iFrame. iSplit; first done.
    iPureIntro. apply uj_units_size.
  Qed.
End Blank.
