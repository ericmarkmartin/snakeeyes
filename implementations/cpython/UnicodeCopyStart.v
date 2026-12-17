From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UnicodeUnit UCS4Frame
  UCS4Input UCS4Span UCS4Mask UCS4Widen UCS4Start NativeRoom UnicodeCopyFrame
  UnicodeCopyCases UnicodeCopyLoops UnicodeCopyPointer.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition native_limits a width (next : stmt) :=
  (Val (cv_count a) <-{IntOp i64} ucs_distance a width;
   Val (cv_until a) <-{PtrOp} ((use{PtrOp} (Val (cv_iter a)))
     at_offset{it_layout (unit_type width), PtrOp, IntOp u64} (unroll_expr (cv_count a)));
   next)%E.

Definition cw_initialize e f route :=
  let a := cw_slots f route in let width := cw_source route in
  (Val (cv_out a) <-{PtrOp} UnOp (CastOp PtrOp) PtrOp
      (cw_pointer (cc_data e) (cc_to f) (cc_i f) (cw_target route));
   Val (cv_iter a) <-{PtrOp} UnOp (CastOp PtrOp) PtrOp
      (cw_pointer (cc_data e) (cc_from f) (cc_j f) width);
   Val (cv_end a) <-{PtrOp} UnOp (CastOp PtrOp) PtrOp
      (cw_limit (cc_data e) (cc_from f) (cc_j f) (cc_n f) width);
   native_limits a width (Goto (cw_test route true)))%E.

Lemma cw_init_lookup e f route :
  cc_blocks e f !! cw_init route = Some (cw_initialize e f route).
Proof. by destruct route. Qed.

Section Start.
  Context `{!refinedcG Σ}.

  Lemma cw_rounded_bound d q width s :
    d ↦{q} native_units width s -∗ loc_in_bounds (source_at d width (unrolled (length s))) 0.
  Proof.
    iIntros "H". iDestruct (heap_mapsto_loc_in_bounds with "H") as "#Hb".
    iApply (loc_in_bounds_offset with "Hb"); first done.
    all: rewrite /source_at unit_offset; simpl; unfold addr.
    - have := unit_positive width. nia.
    - rewrite native_length /character_count. have := unit_positive width.
      have := unrolled_size (length s). nia.
  Qed.

  Lemma native_room_start p width n :
    native_room p width n -∗ loc_in_bounds p 0.
  Proof.
    iIntros "(_ & %v & _ & Hv)". by iApply heap_mapsto_loc_in_bounds_0.
  Qed.

  Lemma wps_native_limits a width p d q s next Q Φ :
    0 < character_count s -> character_count s ∈ i64 ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
    pointer_word (cv_end a) (source_at d width (length s)) -∗
    cv_until a ↦|void*| -∗ cv_count a ↦|it_layout i64| -∗
    d ↦{q} native_units width s -∗
    (cw_cursors a width p d (length s) -∗ d ↦{q} native_units width s -∗
     WPs next {{ Q, Φ }}) -∗
    WPs native_limits a width next {{ Q, Φ }}.
  Proof.
    iIntros (Hn Hfit) "Hiter Hout He Hz Hcount Hraw Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hraw") as "#Hsource".
    iDestruct (source_end_bounds with "Hraw") as "#Hend".
    iDestruct (cw_rounded_bound with "Hraw") as "#Huntil".
    rewrite /native_limits.
    wps_bind. iApply (wp_unit_distance a width d s _ _ Hfit (cw_live _ _ _ _ _ Hn)
      with "Hsource Hend Hiter He Hraw"). iIntros (w Hw) "Hiter He Hraw".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hw with "Hcount"). iIntros "Hcount".
    wps_bind. iApply wp_left_operand.
    iApply (wp_unroll_expr _ (length s) with "Hcount"). iIntros (u Hu) "Hcount".
    iApply wp_right_operand. iApply (read_cursor with "Hiter"). iIntros "Hiter".
    iApply (wp_ptr_offset _ _ d _ _ (Z.of_nat (unrolled (length s))) with "Huntil");
      [apply val_to_of_loc|done|]. iNext.
    iApply (wps_set_word with "Hz"). iIntros "Hz".
    iDestruct (forget_integer with "Hcount") as "Hcount".
    by iApply ("Hnext" with "[$Hiter $Hout $He $Hz $Hcount] Hraw").
  Qed.

  Variable e : cc_symbols.
  Variable f : cc_frame.
  Variable route : cw_route.
  Let a := cw_slots f route.
  Let width := cw_source route.
  Let target := cw_target route.
  Implicit Types (P Q : iProp Σ).

  Lemma wps_cw_start dst i src j x y q s P Q Φ :
    let d := source_at y width j in let p := source_at x target i in
    0 < character_count s ->
    reads_ptr P (call_ptr (cc_data e) src) y -∗
    reads_ptr Q (call_ptr (cc_data e) dst) x -∗
    cc_args_at f dst (Z.of_nat i) src (Z.of_nat j) (character_count s) 0 -∗
    P -∗ Q -∗ cw_temps a -∗ d ↦{q} native_units width s -∗ native_room p target (length s) -∗
    (cc_closed f -∗ P -∗ Q -∗ cw_cursors a width p d (length s) -∗
     d ↦{q} native_units width s -∗ native_room p target (length s) -∗
     WPs Goto (cw_test route true) {{ cc_blocks e f, cc_post e f Φ }}) -∗
    WPs Goto (cw_enter route) {{ cc_blocks e f, cc_post e f Φ }}.
  Proof.
    intros d p.
    iIntros (Hn) "#Hfrom #Hto (Hdst & Hi & Hsrc & Hj & Hn & Hcheck) HP HQ
      (Hiter & Hout & He & Hz & Hcount) Hraw Hroom Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hraw") as "#Hsource".
    iDestruct (source_end_bounds with "Hraw") as "#Hend".
    iDestruct (native_room_start with "Hroom") as "#Htarget".
    iPoseProof (read_cw_pointer _ (cc_to f) (cc_i f) target _ _ i with "Hto Htarget") as "#Houtptr".
    iPoseProof (read_cw_pointer _ (cc_from f) (cc_j f) width _ _ j with "Hfrom Hsource") as "#Hiterptr".
    iPoseProof (read_cw_limit _ _ _ (cc_n f) width y j (length s) with "Hiterptr Hend") as "#Hendptr".
    iApply (wps_goto _ _ _ (Goto (cw_init route))); first by destruct route. iNext.
    iApply (wps_goto _ _ _ _ (cw_init_lookup e f route)). iNext. rewrite /cw_initialize.
    wps_bind. iApply (read_cast with "Houtptr [$Hdst $Hi $HQ]"). iIntros "(Hdst & Hi & HQ)".
    iApply (wps_set_word with "Hout"). iIntros "Hout".
    wps_bind. iApply (read_cast with "Hiterptr [$Hsrc $Hj $HP]"). iIntros "(Hsrc & Hj & HP)".
    iApply (wps_set_word with "Hiter"). iIntros "Hiter".
    wps_bind. iApply (read_cast with "Hendptr [Hsrc Hj HP Hn]"); first by iFrame.
    iIntros "((Hsrc & Hj & HP) & Hn)".
    iApply (wps_set_word with "He"). iIntros "He".
    iAssert (⌜character_count s ∈ i64⌝)%I as %Hfit.
    { iDestruct "Hn" as "(_ & %v & %Hv & _)". iPureIntro. exact (val_to_Z_in_range _ _ _ Hv). }
    iDestruct (close_cc_args f dst _ src _ _ 0 with "[$Hdst $Hi $Hsrc $Hj $Hn $Hcheck]") as "Hclosed".
    iApply (wps_native_limits _ _ _ _ _ _ _ _ _ Hn Hfit with "Hiter Hout He Hz Hcount Hraw").
    iIntros "Hc Hraw". by iApply ("Hnext" with "Hclosed HP HQ Hc Hraw Hroom").
  Qed.
End Start.
