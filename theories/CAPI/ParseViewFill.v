From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text StringBuffers BufferAccess ParseStrings ParseViews.
From SnakeEyes.Iris Require Import Contract ParseViews.
From SnakeEyes.CAPI Require Import Reference Binding Ssize BufferAccess ParseViews.

(* The two FillInfo cases are ordinary API calls with SIMPLE flags and
   readonly=1. In particular neither case consults a buffer slot. *)
Section Fill.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : view_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable format_bytes : loc -> list Z -> iProp Σ.
  Local Notation api := (fill_info_api (exports (sources m)) runtime receiver owned start format_bytes).

  Definition null_entry (fn : loc) :=
    projected_binding (λ p, fill_info_call fn (p,NULL_loc,NULL_loc,
      i2v 0 ssize_t,i2v 1 i32,i2v 0 i32)) (λ _, tt).

  Definition text_entry (fn : loc) :=
    projected_binding (λ a : loc * loc * B * text, fill_info_call fn
      (a.1.1.1,a.1.1.2,start a.1.2,i2v (character_count a.2) ssize_t,i2v 1 i32,i2v 0 i32))
      (λ _, tt).

  Lemma fill_none fn zero :
    start zero = NULL_loc ->
    api fn -∗ fill_null_spec runtime view_space (empty_buffer owned) (null_entry fn).
  Proof.
    iIntros (Hz) "#Hfill !>". iIntros (p w) "Hp Hw".
    iPoseProof ("Hfill" $! p NULL_loc NULL_loc (i2v 0 ssize_t) (i2v 1 i32) (i2v 0 i32)
      None zero 0 true 0 w with "[] [] Hp Hw") as "H"; last first.
    - iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (out _) "[_ H]". iDestruct "H" as (after [-> ->]) "[Hw Hfilled]".
      rewrite /empty_buffer /initialized /= Hz. by iFrame.
    - done.
    - iPureIntro. split; [by symmetry|done].
  Qed.

  Definition canonical h x := (⌜h = address x⌝ ∗ live_argument receiver h (Some x))%I.

  Lemma fill_utf8 fn :
    (forall x w b bytes after,
      utf8_view (views (sources m)) x w (Returned (b,bytes)) after ->
      character_count bytes ∈ ssize_t) ->
    api fn -∗ fill_text_spec m runtime canonical view_space
      (text_buffer owned address start) (text_entry fn).
  Proof.
    iIntros (Hbound) "#Hfill !>". iIntros (p h b bytes x initial w Hview) "[-> Hh] Hp Hw".
    have Hn : index_value (i2v (character_count bytes) ssize_t) (character_count bytes).
    { destruct (val_of_Z_is_Some None ssize_t _ (Hbound _ _ _ _ _ Hview)) as [v Hv].
      rewrite /i2v Hv. by apply (val_to_of_Z _ _ _ _ Hv). }
    iPoseProof ("Hfill" $! p (address x) (start b) (i2v (character_count bytes) ssize_t)
      (i2v 1 i32) (i2v 0 i32) (Some x) b (character_count bytes) true 0 w
      with "[] Hh Hp Hw") as "H".
    { iPureIntro. split; first done. split; first done. split; last done.
      apply Nat2Z.is_nonneg. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out _) "[Hh H]". iDestruct "H" as (after [-> ->]) "[Hw Hfilled]".
    rewrite /canonical. by iFrame.
  Qed.
End Fill.
