From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.

Section Local.
  Context `{!refinedcG Σ}.

  (* This describes a local's bytes, including either encoding of NULL.
     Rights over the referenced object are supplied separately. *)
  Definition pointer_local l v : iProp Σ :=
    (⌜has_layout_loc l void*⌝ ∗ ⌜is_Some (val_to_loc v)⌝ ∗ l ↦ v)%I.

  Lemma wps_get_local a (p get : loc) l next blocks Φ (K : val -> iProp Σ) :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ l ↦|void*| -∗
    WP call_ptr get p {{ v, ⌜is_Some (val_to_loc v)⌝ ∗ K v }} -∗
    (∀ v, a ↦ val_of_loc p -∗ pointer_local l v -∗ K v -∗ WPs next {{ blocks, Φ }}) -∗
    WPs (Val l <-{PtrOp} Call (Val get) [@{expr} use{PtrOp} (Val a)]; next)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "Ha Hl Hget Hnext".
    wps_bind. iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iApply (wp_wand with "Hget"). iIntros (v) "[%Hv Hv]".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hl"). iIntros (Hl) "Hl".
    iApply ("Hnext" with "Ha [Hl] Hv"). by iFrame.
  Qed.

  Lemma wp_read_local l v (Φ : val -> iProp Σ) :
    pointer_local l v -∗ (pointer_local l v -∗ Φ v) -∗
    WP (use{PtrOp} (Val l))%E {{ Φ }}.
  Proof.
    iIntros "(%Hl & %Hv & Hl) Hnext".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length.
    iApply (wp_deref with "Hl"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hl". destruct Hv as [p Hv]. rewrite /mem_cast /= Hv.
    iApply "Hnext". iFrame. iPureIntro. split; first done. by exists p.
  Qed.

  Lemma wp_use_local l v (Φ : val -> iProp Σ) :
    pointer_local l v -∗ (l ↦|void*| -∗ Φ v) -∗
    WP (use{PtrOp} (Val l))%E {{ Φ }}.
  Proof.
    iIntros "Hl Hnext". iApply (wp_read_local with "Hl").
    iIntros "(%Hl & %Hv & Hl)". iApply "Hnext".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length.
    by iExists v; iFrame.
  Qed.

  Lemma wps_use_local l v (drop : loc) next blocks Φ (K : iProp Σ) :
    pointer_local l v -∗ WP Call (Val drop) [Val v] {{ _, K }} -∗
    (l ↦|void*| -∗ K -∗ WPs next {{ blocks, Φ }}) -∗
    WPs (expr: Call (Val drop) [@{expr} use{PtrOp} (Val l)]; next)
      {{ blocks, Φ }}.
  Proof.
    iIntros "Hl Hdrop Hnext".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_use_local with "Hl"). iIntros "Hl".
    iApply (wp_wand with "Hdrop"). iIntros (ignored) "HK".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    by iApply ("Hnext" with "Hl HK").
  Qed.
End Local.
