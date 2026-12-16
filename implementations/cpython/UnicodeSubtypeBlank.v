From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import BufferStorage Immortal GCHeader ObjectBlank
  IntegerCell ReserveCells UnicodeClass UnicodeRecord UnicodeExtent UnicodePartition
  UnicodeIndirectBlock UnicodeSubtypeSource.

Local Open Scope Z_scope.

Section Blank.
  Context `{!refinedcG Σ}.

  (* The first 56 bytes have the compact non-ASCII header layout.
     The indirect data pointer occupies the last eight bytes.
     Neither this stale pointer nor any stale cache is followed. *)
  Lemma us_reclaim p t c n hash d cache :
    type_word p t -∗ full_count p 0 1 -∗ integer_field (p +ₗ 16) i64 n -∗
    integer_field (p +ₗ 24) i64 hash -∗ byte_block (p +ₗ 33) 7 -∗
    ud_indirect_shell p n d cache (us_state p c) -∗
    ⌜has_layout_loc p void*⌝ ∗ byte_block p 64.
  Proof.
    iIntros "Htype Hcount Hlength Hhash Hpad ([_ Hd] & Hstate & _ & Hsize & Hcache)".
    iDestruct (close_count_space with "Hcount") as "[_ Hcount]".
    iAssert (⌜has_layout_loc p void*⌝)%I as %Hp.
    { rewrite block_layout. by iDestruct "Hcount" as "[$ _]". }
    iDestruct (close_type_space with "Htype") as "[_ Htype]".
    iDestruct (forget_integer with "Hlength") as "Hlength".
    iDestruct (forget_integer with "Hhash") as "Hhash".
    iDestruct (forget_integer with "Hstate") as "Hstate".
    iDestruct (forget_integer with "Hsize") as "Hsize".
    iDestruct (forget_word with "Hcache") as "Hcache".
    iDestruct (forget_word with "Hd") as "Hd".
    have H56 := unicode_word_offset p 56 Hp (ex_intro _ 7 eq_refl).
    rewrite (split_block p 64 56 ltac:(lia)) (split_compact_header _ Hp).
    iSplit; first done. iFrame "Hcount Htype Hlength Hhash Hstate Hpad Hsize Hcache".
    by iApply (aligned_block _ void* H56).
  Qed.
End Blank.
