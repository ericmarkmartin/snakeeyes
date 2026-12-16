From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import BufferStorage UnicodeUnit UnicodeClass UnicodeExtent
  UnicodeRecord UnicodeMemory UCS4Room UCS4Input UCS4Span.

From SnakeEyes.CPython Require Export NativeRoom.

Local Open Scope Z_scope.

Section Room.
  Context `{!refinedcG Σ}.

  Lemma new_payload_room h c s :
    has_layout_loc h void* ->
    new_payload h c (character_count s) ⊣⊢ native_room (new_start h c) (class_width c) (length s).
  Proof.
    intros Hh. have Ha := new_end_aligned h c 0 Hh.
    rewrite /new_end /unit_address offset_loc_0 in Ha.
    rewrite /new_payload. have -> : payload_bytes c (character_count s) =
      (ly_size (it_layout (unit_type (class_width c))) * length s)%nat.
    { apply Nat2Z.inj. rewrite payload_length; last by rewrite /character_count; lia.
      by rewrite Nat2Z.inj_mul unit_scale. }
    iSplit; [by iIntros "$"|by iIntros "[_ $]"].
  Qed.

  Lemma wide_split p q s t :
    p ↦{q} units Wide (s ++ t) ⊣⊢
    p ↦{q} units Wide s ∗ ucs_advance p (length s) ↦{q} units Wide t.
  Proof. by rewrite /units flat_map_app heap_mapsto_app units_length Nat2Z.inj_mul. Qed.
End Room.
