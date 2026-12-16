From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UCS4Input UCS4Room
  UCS4Branch UCS4Widen UCS4Step WideCharStorage WideCharFrame WideCharBranch.

Local Open Scope Z_scope.

Definition wc_step f byte :=
  ((!{PtrOp} (Val (wf_dst f))) <-{IntOp i32}
    widen_unit i32 (!{PtrOp} (Val (wf_cursor f byte))) (narrow_width byte);
    ucs_move (wf_cursor f byte) (narrow_width byte) 1
      (ucs_move (wf_dst f) LongWidth 1 (Goto (wc_continue byte))))%E.

Lemma wc_step_lookup e f byte :
  wide_blocks e f !! wc_write byte = Some (wc_step f byte).
Proof. by destruct byte. Qed.

Section Loop.
  Context `{!refinedcG Σ}.
  Variable e : wide_env.
  Variable f : wide_frame.
  Variable byte : bool.
  Let width := narrow_width byte.

  Lemma wps_wc_step d p q c Φ :
    has_layout_loc d (it_layout (unit_type width)) -> c ∈ unit_type width -> codepoint c ->
    pointer_word (wf_cursor f byte) d -∗ pointer_word (wf_dst f) p -∗
    d ↦{q} i2v c (unit_type width) -∗ ucs_room p 1 -∗
    (pointer_word (wf_cursor f byte) (source_at d width 1) -∗
      pointer_word (wf_dst f) (ucs_advance p 1) -∗
      d ↦{q} i2v c (unit_type width) -∗ p ↦ i2v c i32 -∗
      WPs Goto (wc_loop byte) {{ wide_blocks e f, wide_post f Φ }}) -∗
    WPs Goto (wc_write byte) {{ wide_blocks e f, wide_post f Φ }}.
  Proof.
    iIntros (Hd Hfit Hc) "Hsrc Hdst Hread Hroom Hnext".
    iAssert (loc_in_bounds (source_at d width 1) 0) as "#Hend".
    { iApply (source_end_bounds d q width [c]).
      have -> : native_units width [c] = i2v c (unit_type width) by apply app_nil_r. done. }
    iAssert (loc_in_bounds (ucs_advance p 1) 0) as "#Hout".
    { iDestruct (ucs_bound with "Hroom") as "#Hb". iApply (loc_in_bounds_offset with "Hb"); first done.
      all: rewrite /ucs_advance; simpl; unfold addr; lia. }
    have Hsigned : c ∈ i32 by change (-2147483648 ≤ c ≤ 2147483647); unfold codepoint in Hc; lia.
    iDestruct (ucs_word with "Hroom") as "Hwrite".
    iApply (wps_goto _ _ _ _ (wc_step_lookup e f byte)). iNext. rewrite /wc_step.
    iApply (wps_unit_widen i32 _ _ _ _ _ _ _ _ _ _ _ _ Hd Hfit Hsigned
      with "[] [] Hsrc Hdst Hread Hwrite"); [iApply read_cursor|iApply read_cursor|].
    iIntros "Hsrc Hdst Hread Hwrite".
    iApply (wps_ucs_move _ _ width 1 _ _ _ ltac:(done) with "Hend Hsrc"). iIntros "Hsrc".
    iApply (wps_ucs_move _ _ LongWidth 1 _ _ _ ltac:(done) with "Hout Hdst"). iIntros "Hdst".
    iApply (wps_goto _ _ _ (Goto (wc_loop byte))); first by destruct byte.
    iNext. by iApply ("Hnext" with "Hsrc Hdst Hread Hwrite").
  Qed.

  (* The final source and destination cursors may be one past their
     arrays. No extra word or dereference is needed to stop the loop. *)
  Lemma wps_wc_loop d p q s Φ :
    has_layout_loc d (it_layout (unit_type width)) ->
    Forall (λ c, c ∈ unit_type width) s -> valid_text s ->
    pointer_word (wf_cursor f byte) d -∗ pointer_word (wf_dst f) p -∗
    integer_field (wf_n f) i64 (character_count s) -∗ wf_saved f byte ↦|it_layout i64| -∗
    d ↦{q} native_units width s -∗ ucs_room p (length s) -∗
    (wide_space f byte -∗ wf_dst f ↦|void*| -∗ wf_n f ↦|it_layout i64| -∗
      d ↦{q} native_units width s -∗ p ↦ units Wide s -∗
      WPs Goto (wc_exit byte) {{ wide_blocks e f, wide_post f Φ }}) -∗
    WPs Goto (wc_loop byte) {{ wide_blocks e f, wide_post f Φ }}.
  Proof.
    induction s as [|c s IH] in d, p |- *.
    all: iIntros (Hd Hfits Hvalid) "Hi Ho Hn Hsaved Hsrc Hdst Hnext".
    all: iApply (wps_wc_guard with "Hn Hsaved"); [rewrite /character_count; lia|iIntros "Hn Hsaved"].
    - iDestruct (forget_word with "Hi") as "Hi". iDestruct (forget_word with "Ho") as "Ho".
      iDestruct (forget_integer with "Hn") as "Hn".
      iApply ("Hnext" with "[$Hi $Hsaved] Ho Hn Hsrc"). by iApply ucs_blank.
    - inversion Hfits as [|? ? Hfit Hrest]; subst.
      inversion Hvalid as [|? ? Hc Htail]; subst.
      have Hlen : character_count (c :: s) = character_count s + 1 by rewrite /character_count /=; lia.
      rewrite Hlen decide_False; last by rewrite /character_count; lia.
      rewrite Z.add_simpl_r.
      have Hsource : native_units width (c :: s) = native_units width ([c] ++ s) by done.
      have Hone : native_units width [c] = i2v c (unit_type width) by apply app_nil_r.
      have Hsize : length (c :: s) = (1 + length s)%nat by done.
      iEval (rewrite Hsource native_split Hone) in "Hsrc". iDestruct "Hsrc" as "[Hc Hsrc]".
      iEval (rewrite Hsize ucs_split) in "Hdst". iDestruct "Hdst" as "[Hword Hdst]".
      iApply (wps_wc_step _ _ _ _ _ Hd Hfit Hc with "Hi Ho Hc Hword").
      iIntros "Hi Ho Hc Hword".
      iApply (IH _ _ (source_at_alignment _ _ _ Hd) Hrest Htail with "Hi Ho Hn Hsaved Hsrc Hdst").
      iIntros "Hspace Ho Hn Hsrc Hdst".
      iApply ("Hnext" with "Hspace Ho Hn [Hc Hsrc] [Hword Hdst]").
      + rewrite Hsource native_split Hone. by iFrame.
      + have -> : units Wide (c :: s) = i2v c i32 ++ units Wide s by done.
        rewrite heap_mapsto_app i2v_length. by iFrame.
  Qed.
End Loop.
