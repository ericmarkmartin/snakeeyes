From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import Fields IntegerCell UnicodeUnit UCS4Input NativeRoom
  UnicodeCopyCode UnicodeCopyFrame UnicodeCopyRegisters UnicodeFastCopy UnicodeCopyCases
  UnicodeCopyDispatch UnicodeCopyLoops UnicodeCopyStart.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Widen.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q R : iProp Σ).

  Variable e : cc_symbols.
  Variable route : cw_route.
  Let width := cw_source route.
  Let target := cw_target route.

  Definition cw_window x i y j q s R :=
    (let d := source_at y width j in let p := source_at x target i in
     ⌜has_layout_loc d (it_layout (unit_type width)) ∧ Forall (λ c, c ∈ unit_type width) s⌝ ∗
     d ↦{q} native_units width s ∗ native_room p target (length s) ∗
     (d ↦{q} native_units width s -∗ p ↦ native_units target s -∗ R))%I.

  Lemma wps_cw_convert f dst i src j x y q s P Q R :
    0 < character_count s ->
    reads_ptr P (call_ptr (cc_data e) src) y -∗ reads_ptr Q (call_ptr (cc_data e) dst) x -∗
    cc_args_at f dst (Z.of_nat i) src (Z.of_nat j) (character_count s) 0 -∗ cc_temps e f -∗
    P -∗ Q -∗ cw_window x i y j q s (P -∗ Q -∗ R) -∗
    WPs Goto (cw_enter route) {{ cc_blocks e f, cc_post e f (λ _, R) }}.
  Proof.
    iIntros (Hn) "#Hfrom #Hto Hargs Hlocals HP HQ ((%Hd & %Hfit) & Hraw & Hroom & Hnext)".
    iDestruct (cw_slots_open _ _ route with "Hlocals") as "[Htemps Hback]".
    iApply (wps_cw_start e f route dst i src j x y q s _ _ _ Hn
      with "Hfrom Hto Hargs HP HQ Htemps Hraw Hroom").
    iIntros "Hclosed HP HQ Hcursors Hraw Hroom".
    iApply (wps_cw_loops e f route _ _ _ _ _ Hn Hd Hfit with "Hcursors Hraw Hroom").
    iIntros "Htemps Hraw Hout". iSpecialize ("Hback" with "Htemps").
    iSpecialize ("Hnext" with "Hraw Hout HP HQ").
    cc_jump. iApply wps_return. by iFrame.
  Qed.

  (* The first cached data pointers and both kind values survive
     through selection. The macro uses fresh calls to obtain the
     pointers used in the conversion. *)
  Lemma wps_cw_worker f dst i src j x y q s P Q R :
    0 < character_count s ->
    cc_view e src (unit_kind width) y P -∗ cc_view e dst (unit_kind target) x Q -∗
    cc_args_at f dst (Z.of_nat i) src (Z.of_nat j) (character_count s) 0 -∗ cc_temps e f -∗
    P -∗ Q -∗ cw_window x i y j q s (P -∗ Q -∗ R) -∗
    WPs Goto "#1" {{ cc_blocks e f, cc_post e f (λ _, R) }}.
  Proof.
    iIntros (Hn) "#Hsource #Hdest (Hd & Hi & Hs & Hj & Hn & Hcheck) Hlocals HP HQ Hnext".
    iDestruct (cc_registers_open with "Hlocals") as "[[Hfrom Hto] Hback]".
    cc_jump. iApply (wps_cc_side with "Hsource Hs Hfrom HP").
    iIntros "Hs [Hfy Hy] HP". iApply (wps_cc_side with "Hdest Hd Hto HQ").
    iIntros "Hd [Htx Hx] HQ".
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hfy"). iIntros (v Hv) "Hfy".
    iApply wp_right_operand. iApply (wp_read_integer with "Htx"). iIntros (w Hw) "Htx".
    iApply (wp_int_eq _ _ _ _ _ _ Hv Hw). iNext. rewrite bool_decide_false; last apply cw_unequal.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_cw_pick e f route with "Hfy Htx"). iIntros "Hfy Htx".
    iDestruct (cc_side_release _ _ _ _ with "[$Hfy $Hy]") as "Hfrom".
    iDestruct (cc_side_release _ _ _ _ with "[$Htx $Hx]") as "Hto".
    iSpecialize ("Hback" with "[$Hfrom $Hto]").
    iPoseProof "Hsource" as "[_ #Hread]". iPoseProof "Hdest" as "[_ #Hwrite]".
    by iApply (wps_cw_convert f dst i src j x y q s _ _ _ Hn
      with "Hread Hwrite [$Hd $Hi $Hs $Hj $Hn $Hcheck] Hback HP HQ Hnext").
  Qed.

  Theorem wp_fast_widen api dst iv i src jv j nv x y q s P Q R :
    val_to_Z iv i64 = Some (Z.of_nat i) -> val_to_Z jv i64 = Some (Z.of_nat j) ->
    val_to_Z nv i64 = Some (character_count s) -> 0 < character_count s ->
    fntbl_entry api (impl__PyUnicode_FastCopyCharacters (cc_worker e)) -∗
    fntbl_entry (cc_worker e) (cc_body e) -∗
    cc_view e src (unit_kind width) y P -∗ cc_view e dst (unit_kind target) x Q -∗
    P -∗ Q -∗ cw_window x i y j q s (P -∗ Q -∗ R) -∗
    WP fast_call api dst iv src jv nv {{ _, R }}.
  Proof.
    iIntros (Hi Hj Hn Hpos) "Hapi Hworker Hsource Hdest HP HQ Hnext".
    iApply (wp__PyUnicode_FastCopyCharacters _ e _ _ _ _ _ _ _ _ _ Hi Hj Hn with "Hapi").
    iApply (wp_cc_frame _ _ _ _ _ _ _ _ _ _ 0 _ Hi Hj Hn with "Hworker"); first done.
    iIntros (f) "Hargs Hf". iApply (wps_cc_count with "Hargs Hf"). iSplit.
    - iIntros (Hz). lia.
    - iIntros (_) "Hargs Hf".
      by iApply (wps_cw_worker f dst i src j x y q s _ _ _ Hpos
        with "Hsource Hdest Hargs Hf HP HQ Hnext").
  Qed.
End Widen.
