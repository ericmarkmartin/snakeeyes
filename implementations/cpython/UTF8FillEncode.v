From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Widen UnicodeUnit
  UTF8FillFrame UTF8FillResult UTF8FillReady UTF8ViewEnsure.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition encoder_entry e width :=
  match width with
  | ByteWidth => fe_encode1 e
  | ShortWidth => fe_encode2 e
  | LongWidth => fe_encode4 e
  end.

Definition encode_to e width (wr h d : loc) (nv : val) :=
  Call (Val (encoder_entry e width))
    [Val wr; Val h; Val d; Val nv; Val (i2v 1 u32); Val NULL_loc].

Definition encoder_label width :=
  match width with ByteWidth => "#8" | ShortWidth => "#9" | LongWidth => "#10" end.

Definition encode_case e f width :=
  (Val (ff_end f) <-{PtrOp}
      Call (Val (encoder_entry e width)) [Val (ff_writer f); use{PtrOp} (Val (ff_string f));
        use{PtrOp} (Val (ff_data f)); use{IntOp i64} (Val (ff_size f));
        UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 1 i32); Val NULL_loc];
    Goto "#1")%E.

Definition encoder_cases : gmap Z nat := <[1 := 0%nat]> (<[2 := 1%nat]> (<[4 := 2%nat]> ∅)).
Definition encoder_targets := [Goto "#8"; Goto "#9"; Goto "#10"].

Section Encode.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (P : Z -> iProp Σ).

  Definition fill_encoder e h d width n P :=
    (∀ wr nv, ⌜val_to_Z nv i64 = Some n⌝ -∗ writer_slot wr -∗
      WP encode_to e width wr h d nv {{ encoded_output token e h wr P }})%I.

  Lemma wps_encode_case e f h d width n P :
    fill_services token e -∗ fill_inputs f h d width n -∗ fill_scratch f -∗
    fill_encoder e h d width n P -∗
    WPs Goto (encoder_label width) {{ fill_blocks e f, fill_post f (view_status P) }}.
  Proof.
    iIntros "Hservices (Ha & Hn & Hk & Hd) (Hend & Hstart & Hwriter) Hencode".
    iApply (wps_goto _ _ _ (encode_case e f width)); first by destruct width. iNext.
    rewrite /encode_case. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply @wp_value. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hd"). iIntros "Hd".
    iApply (wp_read_integer with "Hn"). iIntros (nv Hnv) "Hn".
    iApply (wp_cast_int _ _ (i2v 1 u32) 1); [done|done|]. iNext. iApply @wp_value.
    iSpecialize ("Hencode" $! (ff_writer f) nv with "[//] Hwriter").
    iApply (wp_wand with "Hencode"). iIntros (v) "Hout".
    iDestruct (forget_integer with "Hn") as "Hn". iDestruct (forget_integer with "Hk") as "Hk".
    iDestruct (forget_word with "Hd") as "Hd".
    by iApply (wps_fill_output with "Hservices Ha [$Hn $Hk $Hd] Hend Hstart Hout").
  Qed.

  (* All three extracted encoder calls pass the strict enum and NULL.
     The Unicode representation rules out the default switch arm. *)
  Theorem wps_encode_dispatch e f h d width n P :
    fill_services token e -∗ fill_inputs f h d width n -∗ fill_scratch f -∗
    fill_encoder e h d width n P -∗
    WPs Switch i32 (use{IntOp i32} (Val (ff_kind f)))%E encoder_cases
      encoder_targets (Goto "#11") {{ fill_blocks e f, fill_post f (view_status P) }}.
  Proof.
    iIntros "Hservices (Ha & Hn & Hk & Hd) Hscratch Hencode".
    rewrite /encoder_targets. wps_bind. iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iApply (wps_switch _ _ _ _ encoder_targets (Goto "#11") encoder_cases _ Hv).
    { destruct width; intros i Hi; vm_compute in Hi; injection Hi as <-; by eexists. }
    iPoseProof (wps_encode_case e f h d width n P
      with "Hservices [$Ha $Hn $Hk $Hd] Hscratch Hencode") as "Hcase".
    by destruct width.
  Qed.
End Encode.
