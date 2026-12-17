From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells Payload PayloadCall UCS4Widen
  UnicodeJoinProbe.

Definition unicode_kind_expr (kind : loc) (a : loc) :=
  Call (Val kind) [(use{PtrOp} (Val a))%E].

Section Registers.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Definition unicode_registers k d := (k ↦|it_layout i32| ∗ d ↦|void*|)%I.
  Definition unicode_registers_at k d width data := (integer_field k i32 width ∗ pointer_word d data)%I.
  Lemma unicode_release_registers k d width data :
    unicode_registers_at k d width data -∗ unicode_registers k d.
  Proof.
    iIntros "[Hk Hd]". iSplitL "Hk"; [by iApply forget_integer|by iApply forget_word].
  Qed.

  Definition unicode_access kind get p width data P :=
    (uj_value P (call_ptr kind p) i32 width ∗
      reads_ptr P (call_ptr get p) data)%I.

  Lemma wps_unicode_side kind get a k d p width data P tail Q Φ :
    unicode_access kind get p width data P -∗ pointer_word a p -∗ unicode_registers k d -∗ P -∗
    (pointer_word a p -∗ unicode_registers_at k d width data -∗ P -∗ WPs tail {{ Q, Φ }}) -∗
    WPs (Val k <-{IntOp i32} unicode_kind_expr kind a;
      Val d <-{PtrOp} size_call_expr get a; tail) {{ Q, Φ }}.
  Proof.
    iIntros "[#Hkind Hdata] Ha [Hk Hd] HP Hnext".
    wps_bind. rewrite /unicode_kind_expr. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply ("Hkind" with "HP"). iIntros (v Hv) "HP".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hk"). iIntros "Hk".
    iPoseProof (read_payload_word a with "Hdata") as "#Hread".
    wps_bind. iApply ("Hread" with "[$Ha $HP]"). iIntros "[Ha HP]".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". by iApply ("Hnext" with "Ha [$Hk $Hd] HP").
  Qed.
End Registers.
