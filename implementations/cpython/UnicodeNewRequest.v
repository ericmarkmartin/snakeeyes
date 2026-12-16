From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell UnicodeClass UnicodeNewFrame UnicodeNewArithmetic
  UnicodeThreshold UnicodeSelection GCMalloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Check.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (K : storage_class -> iProp Σ).

  Definition new_nomemory e Φ := (WP Call (Val (nu_nomemory e)) [] {{ Φ }})%I.

  Definition new_attempt e c n K Φ :=
    if decide (n < 0) then new_error e (nu_bad_size e) Φ else
    if decide (n > allocation_limit c) then new_nomemory e Φ else K c.

  Definition new_request e n m K Φ :=
    if decide (n = 0) then (WP Call (Val (nu_empty e)) [] {{ Φ }})%I else
    if decide (m > 1114111) then new_error e (nu_bad_maximum e) Φ
    else new_attempt e (storage_for m) n K Φ.

  Definition new_ready e n Φ c :=
    (∀ f, ⌜0 < n ≤ allocation_limit c⌝ -∗
      nu_max f ↦|it_layout u32| -∗ new_pointers f -∗ new_parameters f c n -∗
      new_sizes f c -∗ WPs Goto "#4" {{ new_blocks e f, new_post f Φ }})%I.

  Lemma new_check_bounds e f c n Φ :
    n ≠ 0 -> new_attempt e c n (new_ready e n Φ) Φ -∗ new_selected e f c n Φ.
  Proof.
    iIntros (Hnz) "Hrun Hm Hptr (Hn & Hk & Ha) Hsz".
    new_jump. iApply (wps_below_literal with "Hn"); [done|done|]. iIntros "Hn".
    iEval (rewrite /new_attempt) in "Hrun". destruct (decide (n < 0)).
    - new_jump. iApply (wps_new_error with "[-Hrun] Hrun").
      iDestruct (forget_parameters f c n with "[$Hn $Hk $Ha]") as "Hparams".
      iDestruct (forget_sizes with "Hsz") as "Hlen". by iFrame.
    - new_jump. new_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn". iApply wp_right_operand.
      iApply (wp_limit_expr with "Hsz"). iIntros (limit Hlimit) "Hsz".
      iApply (wp_int_gt _ _ _ n (allocation_limit c)); [done|done|]. iNext.
      destruct (decide (n > allocation_limit c)).
      + rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        new_jump. wps_bind. iApply (wp_wand with "Hrun"). iIntros (r) "Hout".
        iDestruct (forget_parameters f c n with "[$Hn $Hk $Ha]") as "Hparams".
        iDestruct (forget_sizes with "Hsz") as "Hlen". iApply wps_return. by iFrame.
      + rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        new_jump. iApply ("Hrun" $! f with "[] Hm Hptr [$Hn $Hk $Ha] Hsz"). iPureIntro. lia.
  Qed.

  (* Zero bypasses even maximum validation. On a non-empty request
     maxchar takes priority over a negative size, and neither error
     consults the allocator. *)
  Theorem wp_new_request e api v u n m Φ :
    val_to_Z v i64 = Some n -> val_to_Z u u32 = Some m ->
    fntbl_entry api (new_body e) -∗ new_request e n m (new_ready e n Φ) Φ -∗
    WP Call (Val api) [Val v; Val u] {{ Φ }}.
  Proof.
    iIntros (Hv Hu) "Hfn Hrun".
    iApply (wp_new_frame _ _ _ _ _ _ _ Hv Hu with "Hfn").
    iIntros (f) "Hn Hm Hk Ha Hlen Hptr".
    new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (s Hs) "Hn". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    iEval (rewrite /new_request) in "Hrun". destruct (decide (n = 0)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      new_jump. wps_bind. iApply (wp_wand with "Hrun"). iIntros (r) "Hout".
      iDestruct (forget_integer with "Hn") as "Hn".
      iDestruct (forget_integer with "Hm") as "Hm". iApply wps_return. by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      new_jump. iApply (wps_select_layout with "Hn Hm Hk Ha Hlen Hptr").
      rewrite /new_select. destruct (decide (m > 1114111)); first done.
      by iApply (new_check_bounds with "Hrun").
  Qed.
End Check.
