From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Memory.
From SnakeEyes.CAPI Require Import Unary WideText Memory.
From SnakeEyes.CPython Require Import UCS4Entry UCS4Frame UCS4Header UCS4Room UCS4Input
  UCS4Short UCS4Arithmetic UCS4Request UCS4Allocate UCS4Dispatch MemoryGC UnicodeData.

Local Open Scope Z_scope.

Section Worker.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Local Instance ucs_library_persistent e width : Persistent (ucs_library e width).
  Proof. destruct width; apply _. Qed.

  Definition ucs_row e links h path width s :=
    (⌜character_count s < max_int i64⌝ ∗ ucs_entries e links path ∗
     ucs_header h path width (character_count s) ∗ ucs_library e width ∗
     ucs_input (data_pointer h path) width s)%I.

  Definition ucs_buffer_result e links h path width s p cap flag old Φ :=
    let chars := required (bool_decide (flag ≠ 0)) s in
    (ucs_row e links h path width s -∗
      if cap <? character_count chars then
        WP ucs_report e {{ _, target UCS4 p cap (Some old)
          (short_write (bool_decide (flag ≠ 0)) cap) -∗ Φ (val_of_loc NULL_loc) }}
      else target UCS4 p cap (Some old) chars -∗ Φ (val_of_loc p))%I.

  (* Return the header and payload loan before the caller constructs a
     diagnostic. On success the loan and the exact prefix are returned
     together. The unused suffix is preserved on either path. *)
  Theorem wp_as_ucs4_into e links core h p cv fv cap flag path width s old Φ :
    val_to_Z cv i64 = Some cap -> val_to_Z fv i32 = Some flag ->
    fntbl_entry core (ucs_body e) -∗ ucs_row e links h path width s -∗
    target UCS4 p cap (Some old) [] -∗
    ucs_buffer_result e links h path width s p cap flag old Φ -∗
    WP transfer core h p cv fv {{ Φ }}.
  Proof.
    iIntros (Hcv Hfv) "Hfn (%Hbound & #Hentries & Hheader & #Hlib & Hinput) Htarget Hnext".
    iAssert (⌜p ≠ NULL_loc⌝)%I as %Hnz.
    { iDestruct "Htarget" as "[%H _]". iPureIntro. intros ->. by destruct H as [H _]. }
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Htarget" as "[_ Hbytes]". by iApply (heap_mapsto_loc_in_bounds_0 with "Hbytes"). }
    iApply (wp_ucs_header _ _ _ _ _ _ _ _ _ _ _ _ _ Hcv Hfv (λ _, Hbound)
      with "Hfn Hentries [] Hheader"); first by iApply wp_if_precond_alloc.
    iIntros (f) "Hheader Hcounts Hdata Hworker". rewrite bool_decide_false; last done.
    iApply (wps_ucs_capacity with "Hcounts Hdata Hworker Htarget").
    rewrite -required_length /ucs_buffer_result.
    destruct (Z.ltb_spec cap (character_count (required (bool_decide (flag ≠ 0)) s))) as [Hshort|Hfits].
    - by iApply ("Hnext" with "[$Hentries $Hheader $Hlib $Hinput]").
    - iIntros "Hidle Hdata Hworker Htarget".
      iDestruct (ucs_target _ _ _ _ Hfits with "Htarget") as "[Hroom Hclose]".
      iApply (wps_ucs_transfer with "Hlib Hidle Hdata Hworker Hinput Hroom").
      iIntros "Hinput Hbytes".
      by iApply ("Hnext" with "[$Hentries $Hheader $Hlib $Hinput] (Hclose Hbytes)").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition ucs_copy_result e links h path width s Φ :=
    ((ucs_row e links h path width s -∗
      WP Call (Val (uc_nomem e)) [] {{ _, Φ (val_of_loc NULL_loc) }}) ∧
     (∀ p, ucs_row e links h path width s -∗
       owned (token MemDomain) UCS4 (val_of_loc p) (terminated s) -∗ Φ (val_of_loc p)))%I.

  Theorem wp_as_ucs4_alloc e links core h path width s Φ :
    fntbl_entry core (ucs_body e) -∗ ucs_row e links h path width s -∗
    (⌜character_count (terminated s) ≤ ucs_limit⌝ -∗
      malloc_api (aligned_ticket token) MemDomain (uc_malloc e)) -∗
    ucs_copy_result e links h path width s Φ -∗
    WP transfer core h NULL_loc (i2v 0 i64) (i2v 1 i32) {{ Φ }}.
  Proof.
    iIntros "Hfn (%Hbound & #Hentries & Hheader & #Hlib & Hinput) Hmalloc Hnext".
    iApply (wp_ucs_header e links core h NULL_loc (i2v 0 i64) (i2v 1 i32) 0 1 path width (character_count s) Φ ltac:(done) ltac:(done) (λ _, Hbound)
      with "Hfn Hentries [] Hheader"); first iApply wp_if_precond_null.
    iIntros (f) "Hheader Hcounts Hdata Hworker".
    rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
    iEval (rewrite -(required_length s 1)) in "Hcounts".
    iApply (wps_ucs_allocate token _ _ _ _ _ _ (length (terminated s)) with
      "Hcounts Hdata Hworker Hmalloc"). iSplit.
    - iDestruct "Hnext" as "[Hfail _]".
      by iApply ("Hfail" with "[$Hentries $Hheader $Hlib $Hinput]").
    - iIntros (p) "(%Hnz & Htoken & Hroom) Hidle Hdata Hworker".
      iAssert (⌜has_layout_loc p (it_layout u32)⌝)%I as %Hp; first by iDestruct "Hroom" as "[$ _]".
      iApply (wps_ucs_transfer with "Hlib Hidle Hdata Hworker Hinput Hroom").
      iIntros "Hinput Hbytes". iDestruct "Hnext" as "[_ Hsuccess]".
      iApply ("Hsuccess" $! p with "[$Hentries $Hheader $Hlib $Hinput] [Htoken Hbytes]"); first done.
      iExists p. rewrite units_length. iFrame. iPureIntro. by rewrite val_to_of_loc.
  Qed.
End Worker.
