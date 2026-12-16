From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch Ssize PointerArray.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck Payload
  ReserveCells ListCells ListSlots ListExtendCode ListExtendFrame ListExtendLoop ListExtendSource.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Copy.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition extension_copy e p q t flags is_list base cap xs src frac ys Φ :=
    (list_items p base ∗ list_slots token base xs cap ∗ source_fields q t flags ∗
     source_items is_list q src ∗ pointer_array src frac ys ∗
     extend_refs e ys
       (list_items p base -∗ list_slots token base (xs ++ ys) cap -∗
        source_fields q t flags -∗ source_items is_list q src -∗
        pointer_array src frac ys ={⊤}=∗ Φ (i2v 0 i32)))%I.

  (* Source selection follows the resize. The destination offset is the
     old receiver length, so the loop only initializes reserved cells. *)
  Theorem wps_extension_copy e f p q t flags is_list base cap xs src frac ys Φ :
    feature flags (1 ≪ 25) = is_list ->
    0 < Z.of_nat (length ys) ≤ max_int i64 ->
    Z.of_nat (length xs) + Z.of_nat (length ys) ≤ cap ->
    extension_readers e is_list -∗ extension_args f p q -∗ extension_scratch f -∗
    number (xf_m f) (length xs) -∗ number (xf_n f) (length ys) -∗
    extension_copy e p q t flags is_list base cap xs src frac ys Φ -∗
    WPs Goto "#2" {{ extension_blocks e f, extension_post e f Φ }}.
  Proof.
    iIntros (Hflag Hlen Hcap) "Hreads [[%Ha Ha] [%Hb Hb]] (Hi & Ho & Hd & Hs) Hm Hn
      (Hitems & Hdst & Hfamily & Hbase & Hsrc & Hrefs)".
    iAssert (loc_in_bounds (base offset{void*}ₗ length xs) 0) as "#Bd".
    { iDestruct (list_slots_next token base xs cap NULL_loc ltac:(lia) with "Hdst") as "[Hgap _]".
      iDestruct "Hgap" as (v _ _) "Hv". by iApply (heap_mapsto_loc_in_bounds_0 with "Hv"). }
    iPoseProof (read_extension_source e _ q t flags is_list src Hb Hflag with "Hreads") as "#Hread".
    extension_jump. wps_bind. iApply ("Hread" with "[$Hb $Hfamily $Hbase]").
    iIntros "(Hb & Hfamily & Hbase)".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hs". wps_bind. iApply wp_left_operand.
    iDestruct "Hm" as (mv [Hm Hmv]) "Hm".
    iApply (wp_int_local _ _ _ _ _ Hm Hmv with "Hm"). iIntros "Hm".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Harray".
    iApply wp_right_operand. iApply ("Harray" with "[$Ha $Hitems]"). iIntros "[Ha Hitems]".
    iApply (wp_ptr_offset with "Bd"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first done.
    iIntros (Hi) "Hi".
    iApply (wps_extension_loop token e f base xs [] ys cap src frac (length ys) _ _
      ltac:(lia) Hcap eq_refl with "[$Hs] [$Hd] [Hi] Hn Ho Hsrc [Hdst] Hrefs"); try done.
    { iExists (i2v 0 i64). by iFrame. }
    { by rewrite app_nil_r. }
    iIntros "Hscratch Hn Hsrc Hdst Hfinish".
    iMod ("Hfinish" with "Hitems Hdst Hfamily Hbase Hsrc") as "HΦ".
    extension_jump. iApply wps_return.
    iPoseProof (forget_int _ _ _ _ Hm Hmv with "Hm") as "Hm".
    iPoseProof (number_layout with "Hn") as "Hn".
    iApply (extension_close _ _ p q with "[Ha Hb Hscratch Hm Hn] HΦ").
    rewrite /extension_start /extension_args /pointer_word. by iFrame.
  Qed.
End Copy.
