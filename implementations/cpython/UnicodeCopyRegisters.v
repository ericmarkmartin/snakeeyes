From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells Payload PayloadCall UCS4Widen
  UnicodeJoinProbe UnicodeCopyFrame.

Definition cc_read_kind e (a : loc) :=
  Call (Val (cc_kind e)) [(use{PtrOp} (Val a))%E].

Section Registers.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Definition cc_side k d := (k ↦|it_layout i32| ∗ d ↦|void*|)%I.
  Definition cc_side_at k d width data := (integer_field k i32 width ∗ pointer_word d data)%I.
  Definition cc_registers s :=
    (cc_side (cc_from_kind s) (cc_from_data s) ∗ cc_side (cc_to_kind s) (cc_to_data s))%I.

  (* The worker also has six conversion loops and a checked narrowing
     path. Return their stack cells untouched on the byte-copy path. *)
  Lemma cc_registers_open e s :
    cc_temps e s -∗ cc_registers s ∗ (cc_registers s -∗ cc_temps e s).
  Proof.
    rewrite /cc_temps /cc_temps_of /cc_slots /cc_body /=.
    iIntros "(S0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 &
      S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18 & S19 &
      S20 & S21 & S22 & S23 & S24 & S25 & S26 & S27 & S28 & S29 &
      S30 & S31 & S32 & S33 & S34 & S35 & S36 & S37 & _)".
    iSplitL "S0 S13 S28 S36"; first by iFrame.
    iIntros "((S36 & S28) & S0 & S13)".
    by iFrame "S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15
      S16 S17 S18 S19 S20 S21 S22 S23 S24 S25 S26 S27 S28 S29 S30 S31
      S32 S33 S34 S35 S36 S37".
  Qed.

  Lemma cc_side_release k d width data :
    cc_side_at k d width data -∗ cc_side k d.
  Proof.
    iIntros "[Hk Hd]". iSplitL "Hk"; [by iApply forget_integer|by iApply forget_word].
  Qed.

  Definition cc_view e p width data P :=
    (uj_value P (call_ptr (cc_kind e) p) i32 width ∗
      reads_ptr P (call_ptr (cc_data e) p) data)%I.

  Lemma wps_cc_side e a k d p width data P tail Q Φ :
    cc_view e p width data P -∗ pointer_word a p -∗ cc_side k d -∗ P -∗
    (pointer_word a p -∗ cc_side_at k d width data -∗ P -∗ WPs tail {{ Q, Φ }}) -∗
    WPs (Val k <-{IntOp i32} cc_read_kind e a;
      Val d <-{PtrOp} size_call_expr (cc_data e) a; tail) {{ Q, Φ }}.
  Proof.
    iIntros "[#Hkind Hdata] Ha [Hk Hd] HP Hnext".
    wps_bind. rewrite /cc_read_kind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply ("Hkind" with "HP"). iIntros (v Hv) "HP".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hk"). iIntros "Hk".
    iPoseProof (read_payload_word a with "Hdata") as "#Hread".
    wps_bind. iApply ("Hread" with "[$Ha $HP]"). iIntros "[Ha HP]".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". by iApply ("Hnext" with "Ha [$Hk $Hd] HP").
  Qed.
End Registers.
