From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls Comparison.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import Probe RichFrame RichModel RichTypes RichProbe RichAttempt
  RichFallback RichDispatchCode.

Local Open Scope string_scope.

Definition rd_remaining (seen : bool) := if seen then [] else [true].

Section Order.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable slots : rich_slots W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : rich_symbols.
  Variable t : loc.

  Local Notation pair := (rd_pair runtime receiver).
  Local Notation answer := (rd_answer runtime receiver owned).
  Local Notation entries := (rd_entries model slots runtime receiver owned env).
  Local Notation defaults := (rd_defaults model runtime receiver owned env t).

  Lemma wps_rd_forward f p q i op seen x y w :
    rich_agreement model slots -> rd_layout f -> val_to_Z i i32 = Some (comparison_code op) ->
    entries -∗ defaults -∗ rd_idle f t p q i seen -∗ pair p q x y w -∗
    WPs Goto "#1" {{ rd_blocks env f, rd_post f
      (answer p q x y (rd_run model op x y (false :: rd_remaining seen) w)) }}.
  Proof.
    iIntros (Hagree Hl Hi) "#Hentries #Hdefaults Hstack HP".
    iPoseProof "Hentries" as "[#Htype _]".
    iApply (wps_rd_try model slots runtime receiver owned env Forward (rd_remaining seen)
      f t p q i seen op x y w ltac:(done) Hagree Hl Hi with "Hentries Hstack HP").
    iIntros (mid) "(Hargs & Hr & Hc & Hf) HP".
    have [_ [_ [_ [_ [_ [Hc _]]]]]] := Hl.
    rich_jump. wps_bind. iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hc (i2v_bool_Some seen i32) with "Hc"). iIntros "Hc".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z seen)); [done|apply i2v_bool_Some|]. iNext.
    iAssert (rd_idle f t p q i seen) with "[Hargs Hr Hc Hf]" as "Hstack". { by iFrame. }
    destruct seen.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. rich_jump.
      by iApply (wps_rd_fallback _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hi
        with "Htype Hdefaults Hstack HP").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_rd_try model slots runtime receiver owned env LastReverse []
        f t p q i false op x y mid ltac:(done) Hagree Hl Hi with "Hentries Hstack HP").
      iIntros (after) "Hstack HP".
      by iApply (wps_rd_fallback _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hi
        with "Htype Hdefaults Hstack HP").
  Qed.

  Lemma wps_rd_start f p q i x y w Φ :
    rd_layout f -> rd_class_entries slots runtime receiver env -∗
    rd_args f t p q i -∗ rd_res f ↦|void*| -∗ rd_checked f ↦|it_layout i32| -∗
    rd_func f ↦|void*| -∗ pair p q x y w -∗
    (rd_idle f t p q i false -∗ pair p q x y w -∗
      WPs Goto (if rd_priority slots w x y then "#22" else "#1") {{ rd_blocks env f, Φ }}) -∗
    WPs Goto "#0" {{ rd_blocks env f, Φ }}.
  Proof.
    iIntros ((_ & Ha & Hb & _)) "#Hclasses (Ht & Ha & Hb & Hi) Hr Hc Hf HP Hnext".
    iPoseProof (read_rd_priority slots runtime receiver env _ _ p q x y w Ha Hb
      with "Hclasses") as "#Htest".
    rich_jump. iApply (wps_store _ _ _ (IntOp i32) with "Hc"); first done.
    iIntros (_) "Hc". wps_bind.
    iApply ("Htest" with "[$Ha $Hb $HP]"). iIntros (v Hv) "(Ha & Hb & HP)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (rd_priority slots w x y); last rich_jump.
    all: by iApply ("Hnext" with "[$Ht $Ha $Hb $Hi $Hr $Hc $Hf] HP").
  Qed.

  (* A subtype with no slot does not reserve the reverse position.
     If the forward callback declines, the last site reads the slot
     again in the resulting world. *)
  Lemma wps_rd_order f p q i op x y w :
    rich_agreement model slots -> rd_layout f -> val_to_Z i i32 = Some (comparison_code op) ->
    entries -∗ defaults -∗ rd_idle f t p q i false -∗ pair p q x y w -∗
    WPs Goto (if rd_priority slots w x y then "#22" else "#1")
      {{ rd_blocks env f, rd_post f (answer p q x y (comparison_body model op x y w)) }}.
  Proof.
    iIntros (Hagree Hl Hi) "#Hentries #Hdefaults Hstack HP".
    rewrite /comparison_body (rd_order _ _ Hagree).
    destruct (rd_priority slots w x y); last first.
    { by iApply (wps_rd_forward f p q i op false x y w Hagree Hl Hi
        with "Hentries Hdefaults Hstack HP"). }
    iPoseProof "Hentries" as "(#Htype & #Hslots & #Hcalls)".
    iApply (wps_rd_probe slots runtime receiver env FirstReverse f t p q i false x y w _
      Hl with "Htype Hslots Hstack HP").
    iIntros "Hloaded HP". cbn [rd_select rd_reverse].
    destruct (rd_lookup slots w y) as [fn|] eqn:Hfn.
    - iApply (wps_rd_apply model slots runtime receiver owned env FirstReverse [false]
        f t p q i false fn op x y w Hagree Hl Hi Hfn with "Hcalls Hloaded HP").
      iIntros (after) "Hstack HP".
      by iApply (wps_rd_forward f p q i op true x y after Hagree Hl Hi
        with "Hentries Hdefaults Hstack HP").
    - by iApply (wps_rd_forward f p q i op false x y w Hagree Hl Hi
        with "Hentries Hdefaults Hloaded HP").
  Qed.
End Order.
