From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import BufferStorage GCHeader Immortal ObjectBlank.

Section Block.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* A plain fixed-size object has no collector prefix or size word. *)
  Lemma close_fixed_object p ty n :
    token ObjectDomain p (16 + n)%nat -∗ full_count p 0 1 -∗ type_word p ty -∗
    byte_block (p +ₗ 16) n -∗ ∃ raw, owned_block token ObjectDomain p raw.
  Proof.
    iIntros "Hticket Hcount Htype Hbytes".
    iPoseProof (close_count_space with "Hcount") as "[_ Hcount]".
    iPoseProof (close_type_space with "Htype") as "[_ Htype]".
    iAssert (byte_block p (16 + n)) with "[Hcount Htype Hbytes]" as "Hblock".
    { iEval (rewrite block_layout) in "Hcount Htype".
      rewrite (split_block p (16+n) 8 ltac:(lia)) (split_block _ (16+n-8) 8 ltac:(lia)) shift_loc_assoc.
      replace (16 + n - 8 - 8)%nat with n by lia.
      iDestruct "Hcount" as "[_ $]". iDestruct "Htype" as "[_ $]". done. }
    iDestruct "Hblock" as (raw Hlen) "Hraw". iExists raw. rewrite /owned_block Hlen. by iFrame.
  Qed.
End Block.
