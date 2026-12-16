From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Memory.
From SnakeEyes.CAPI Require Import Stack Branch Memory WideText.
From SnakeEyes.CPython Require Import IntegerCell Payload ReserveCells UnicodeAllocation UnicodeNew MemoryGC
  UCS4Arithmetic UCS4Request WideCharFrame WideCharCall WideCharRow WideCharStorage.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma reads_wchar_count a s :
    character_count s < max_int i64 ->
    ⊢ reads_size (integer_field a i64 (character_count s)) (wchar_count a)
      (Z.of_nat (length (terminated s))).
  Proof.
    intros Hbound. iIntros "!>" (Φ).
    change (Z.of_nat (length (terminated s))) with (character_count (terminated s)).
    rewrite terminated_count. by iApply wp_wchar_count.
  Qed.

  Definition wa_ready f h p d s :=
    (pointer_word (wa_text f) h ∗ pointer_word (wa_out f) p ∗
      pointer_word (wa_x f) d ∗ integer_field (wa_y f) i64 (character_count s))%I.

  (* The count expression in PyMem_New occurs twice. It is evaluated
     for the second time only after the multiplication guard passes. *)
  Lemma wps_wa_allocate e links f h p path width s Φ :
    wa_args f true h p 0 -∗ wc_row e links h path width s -∗
    (⌜character_count (terminated s) ≤ ucs_limit⌝ -∗
      malloc_api (aligned_ticket token) MemDomain (wc_malloc e)) -∗
    ((wc_row e links h path width s -∗
      WP Call (Val (wc_nomemory e)) [] {{ _, Φ (val_of_loc NULL_loc) }}) ∧
     (∀ d, wc_row e links h path width s -∗ wa_ready f h p d s -∗
       ucs_alloc token (length (terminated s)) d -∗
       WPs Goto "#3" {{ wa_blocks e f true, wa_post f true Φ }})) -∗
    WPs Goto "#2" {{ wa_blocks e f true, wa_post f true Φ }}.
  Proof.
    iIntros "(Ha & Hb & Hx & Hy) Hrow Hmalloc Hnext".
    iAssert (⌜character_count s < max_int i64⌝)%I as %Hbound;
      first by iDestruct "Hrow" as "[[$ _] _]".
    wide_jump. wps_bind. iApply (wp_wchar_length with "Ha Hrow"). iIntros (v Hv) "Ha Hrow".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hy"). iIntros "Hy".
    wps_bind. iApply wp_operand.
    iApply (wp_four_byte_request token (wc_malloc e) _ _ (length (terminated s))
      with "[] Hy Hmalloc"); first by iApply reads_wchar_count.
    iIntros (u) "Hy Hspace". iApply (wp_cast_space with "Hspace"). iIntros "Hspace".
    iApply (wps_unicode_space with "Hx Hspace"). iSplit.
    - iIntros "Hx _". iDestruct "Hnext" as "[Hfail _]". wide_jump. wps_bind.
      iApply (wp_wand with "(Hfail Hrow)"). iIntros (r) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iDestruct (forget_integer with "Hy") as "Hy". iApply wps_return.
      by iApply (wa_forget f true h p 0 with "[$Ha $Hb $Hx $Hy] HΦ").
    - iIntros (d [_ Hd]) "Hx Halloc". iDestruct "Hnext" as "[_ Hok]".
      wide_jump. iApply ("Hok" with "Hrow [$Ha $Hb $Hx $Hy] Halloc"). done.
  Qed.
End Allocate.
