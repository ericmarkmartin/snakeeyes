From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Ssize BufferAccess.
From SnakeEyes.CPython Require Import IntegerCell TruthOps BufferStorage BufferFillSpace
  ByteArrayConcatCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ac_sentinel :=
  UnOp (CastOp (IntOp i64)) (IntOp i32) (UnOp NegOp (IntOp i32) (i2v 1 i32)).
Definition ac_read (p : loc) := (use{IntOp i64} ((Val p) at{struct_opaque_buffer} "len"))%E.

Section Length.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ac_length (p : loc) n :=
    (loc_in_bounds p 80 ∗ integer_field (p +ₗ 16) i64 n)%I.

  Lemma wp_ac_length p n Φ :
    ac_length p n -∗
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ ac_length p n -∗ Φ v) -∗
    WP ac_read p {{ Φ }}.
  Proof.
    iIntros "[#Hp Hlen] Hpost". rewrite /ac_read. wp_bind.
    iApply (wp_get_member _ _ p struct_opaque_buffer with "Hp"); [apply val_to_of_loc|by eexists|].
    iNext. iApply (wp_read_integer with "Hlen"). iIntros (v Hv) "Hlen".
    by iApply ("Hpost" with "[] [$Hp $Hlen]").
  Qed.

  Lemma wp_ac_sentinel Φ :
    (∀ v, ⌜val_to_Z v i64 = Some (-1)⌝ -∗ Φ v) -∗ WP ac_sentinel {{ Φ }}.
  Proof.
    iIntros "Hpost". rewrite /ac_sentinel. iApply wp_operand.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_integer_cast _ _ (-1)); [done|done|done].
  Qed.

  (* Enough information to skip release even after a failed acquisition.
     The rest of the stack slot may still be uninitialized. *)
  Definition ac_unused p :=
    (ac_length p (-1) ∗ (ac_length p (-1) -∗ view_space p))%I.

  Lemma reuse_unused p : ac_unused p -∗ view_space p.
  Proof. iIntros "[Hlen Hclose]". by iApply "Hclose". Qed.

  Lemma wps_ac_init p s Q Φ :
    view_space p -∗ (ac_unused p -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((Val p) at{struct_opaque_buffer} "len" <-{IntOp i64} ac_sentinel; s) {{ Q, Φ }}.
  Proof.
    iIntros "Hp Hnext". iPoseProof (storage_bounds with "Hp") as "#Hb".
    rewrite /view_space !block_layout /= (split_block _ 80 16 ltac:(lia)) /=.
    rewrite (split_block _ 64 8 ltac:(lia)) /=.
    iDestruct "Hp" as "(%Hp & Hbefore & Hlen & Hafter)".
    iAssert ((p +ₗ 16) ↦|it_layout i64|)%I with "[Hlen]" as "Hfield".
    { rewrite block_layout. iFrame. iPureIntro.
      eapply has_layout_loc_trans'; [exact (has_layout_ly_offset p 16 _ Hp)|vm_compute; lia]. }
    wps_bind. iApply wp_ac_sentinel. iIntros (v Hv).
    wps_bind. iApply (wp_get_member _ _ p struct_opaque_buffer with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hfield"). iIntros "Hlen".
    iApply "Hnext". iSplitL "Hlen"; first by iFrame "Hb Hlen".
    iIntros "[_ Hlen]". iPoseProof (field_block with "Hlen") as "Hlen".
    rewrite /view_space block_layout /= (split_block _ 80 16 ltac:(lia)) /=.
    rewrite (split_block _ 64 8 ltac:(lia)) /=. by iFrame.
  Qed.
End Length.
