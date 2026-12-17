From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell Payload PayloadCall
  UnicodeUnit UCS4Frame UCS4Widen UCS4Input UCS4Start NativeRoom UnicodeCopyCases
  UnicodeCopyLoops UnicodeCopyStart UnicodeUnitFrame UnicodeUnitRoute UnicodeUnitEnd.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uu_initialize e f route :=
  let a := uu_slots f route in let width := uu_source route in
  (Val (cv_out a) <-{PtrOp} UnOp (CastOp PtrOp) PtrOp
      (UnOp (CastOp PtrOp) PtrOp (size_call_expr (uu_data e) (uf_res f)));
   ucs_mirror (uf_units f) (cv_iter a)
     (Val (cv_end a) <-{PtrOp} UnOp (CastOp PtrOp) PtrOp (uu_end width f);
      native_limits a width (Goto (uu_test route true))))%E.

Lemma uu_init_lookup e f route :
  uu_blocks e (uu_source route) f !! uu_init route = Some (uu_initialize e f route).
Proof. by destruct route. Qed.

Section Narrow.
  Context `{!refinedcG Σ}.

  Definition uu_write e p target s (R : iProp Σ) :=
    (∃ T dst, reads_ptr T (call_ptr (uu_data e) p) dst ∗ T ∗
      native_room dst target (length s) ∗ (T -∗ dst ↦ native_units target s -∗ R))%I.

  Variable e : uu_symbols.
  Variable f : uu_frame.
  Variable route : uu_route.
  Let a := uu_slots f route.
  Let width := uu_source route.
  Let target := uu_target route.

  Lemma wps_uu_narrow p d q s R Φ :
    0 < character_count s ->
    has_layout_loc d (it_layout (unit_type width)) ->
    Forall (λ c, c ∈ unit_type width) s -> Forall (λ c, c ∈ unit_type target) s ->
    pointer_word (uf_res f) p -∗ pointer_word (uf_units f) d -∗
    integer_field (uf_count f) i64 (character_count s) -∗ uu_temps width f -∗
    d ↦{q} native_units width s -∗ uu_write e p target s R -∗
    (pointer_word (uf_res f) p -∗ pointer_word (uf_units f) d -∗
      integer_field (uf_count f) i64 (character_count s) -∗ uu_temps width f -∗
      d ↦{q} native_units width s -∗ R -∗ WPs Goto "#4" {{ uu_blocks e width f, Φ }}) -∗
    WPs Goto (uu_enter route) {{ uu_blocks e width f, Φ }}.
  Proof.
    iIntros (Hn Hd Hsrc Hdst) "Hr Hu Hn Htemps Hraw (%T & %dst & #Hdata & HT & Hroom & Hfinish) Hnext".
    iDestruct (uu_slots_open f route with "Htemps") as "[(Hi & Ho & He & Hz & Hcount) Hback]".
    iDestruct (source_end_bounds with "Hraw") as "#Hend".
    iPoseProof (read_uu_end width f d (length s) with "Hend") as "#Hlimit".
    iPoseProof (read_payload_word (uf_res f) with "Hdata") as "#Hres".
    iPoseProof (read_cast with "Hres") as "#Hto".
    iApply (wps_goto _ _ _ (Goto (uu_init route))); first by destruct route. iNext.
    iApply (wps_goto _ _ _ _ (uu_init_lookup e f route)). iNext. rewrite /uu_initialize.
    wps_bind. iApply (read_cast with "Hto [$Hr $HT]"). iIntros "[Hr HT]".
    iApply (wps_set_word with "Ho"). iIntros "Ho".
    iApply (wps_ucs_mirror with "Hu Hi"). iIntros "Hu Hi".
    wps_bind. iApply (read_cast with "Hlimit [$Hu $Hn]"). iIntros "[Hu Hn]".
    iApply (wps_set_word with "He"). iIntros "He".
    iAssert (⌜character_count s ∈ i64⌝)%I as %Hfit.
    { iDestruct "Hn" as "(_ & %v & %Hv & _)". iPureIntro. exact (val_to_Z_in_range _ _ _ Hv). }
    iApply (wps_native_limits a width _ _ _ _ _ _ _ Hn Hfit with "Hi Ho He Hz Hcount Hraw").
    iIntros "Hc Hraw".
    iApply (wps_native_loops a width target (uu_test route) (uu_step route) (uu_exit route)
      (uu_blocks e width f) dst d q s Φ (uu_test_lookup e f route) (uu_step_lookup e f route)
      ltac:(by destruct route) Hn Hd Hsrc Hdst with "Hc Hraw Hroom").
    iIntros "Htemps Hraw Hout". iApply (wps_uu_exit e f route).
    by iApply ("Hnext" with "Hr Hu Hn (Hback Htemps) Hraw (Hfinish HT Hout)").
  Qed.
End Narrow.
