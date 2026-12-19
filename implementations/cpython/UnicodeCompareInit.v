From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell Payload PayloadCall UCS4Widen
  NamedLocals UnicodeUnit UnicodeRegisters UnicodeJoinProbe UnicodeSliceMeasure
  UnicodeComparePlan UnicodeCompareFrame UnicodeCompareSwitch.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uo_init e (a b : loc) (f : var_name -> loc) :=
  (Val (f "kind1") <-{IntOp i32} unicode_kind_expr (uo_kind e) a;
   Val (f "kind2") <-{IntOp i32} unicode_kind_expr (uo_kind e) b;
   Val (f "data1") <-{PtrOp} size_call_expr (uo_data e) a;
   Val (f "data2") <-{PtrOp} size_call_expr (uo_data e) b;
   Val (f "len1") <-{IntOp i64} size_call_expr (uo_length e) a;
   Val (f "len2") <-{IntOp i64} size_call_expr (uo_length e) b;
   Val (f "len") <-{IntOp i64} ul_minimum (f "len1") (f "len2");
   uo_switch (f "kind1") uo_first "#11")%E.

Lemma uo_init_lookup e a b f : uo_blocks e a b f !! "#0" = Some (uo_init e a b f).
Proof. done. Qed.

Section Read.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ) (f : var_name -> loc).

  Definition uo_access e p d width n P :=
    (unicode_access (uo_kind e) (uo_data e) p (unit_kind width) d P ∗
      reads_size P (call_ptr (uo_length e) p) n)%I.

  Lemma wps_uo_kind api a k p width P next Q Φ :
    uj_value P (call_ptr api p) i32 width -∗ pointer_word a p -∗ k ↦|it_layout i32| -∗ P -∗
    (pointer_word a p -∗ integer_field k i32 width -∗ P -∗ WPs next {{ Q, Φ }}) -∗
    WPs (Val k <-{IntOp i32} unicode_kind_expr api a; next) {{ Q, Φ }}.
  Proof.
    iIntros "#Hread Ha Hk HP Hnext".
    wps_bind. rewrite /unicode_kind_expr. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply ("Hread" with "HP"). iIntros (v Hv) "HP".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hk"). iIntros "Hk".
    by iApply ("Hnext" with "Ha Hk HP").
  Qed.

  Lemma wps_uo_data api a b p d P next Q Φ :
    reads_ptr P (call_ptr api p) d -∗ pointer_word a p -∗ b ↦|void*| -∗ P -∗
    (pointer_word a p -∗ pointer_word b d -∗ P -∗ WPs next {{ Q, Φ }}) -∗
    WPs (Val b <-{PtrOp} size_call_expr api a; next) {{ Q, Φ }}.
  Proof.
    iIntros "Hread Ha Hb HP Hnext".
    iPoseProof (read_payload_word a with "Hread") as "#Hcall".
    wps_bind. iApply ("Hcall" with "[$Ha $HP]"). iIntros "[Ha HP]".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". by iApply ("Hnext" with "Ha [$Hb] HP").
  Qed.

  Definition uo_spans f d r len :=
    (pointer_word (f "data1") d ∗ pointer_word (f "data2") r ∗ integer_field (f "len") i64 len)%I.

  Definition uo_saved a b f n m :=
    (a ↦|void*| ∗ b ↦|void*| ∗ f "kind1" ↦|it_layout i32| ∗ f "kind2" ↦|it_layout i32| ∗
      integer_field (f "len1") i64 n ∗ integer_field (f "len2") i64 m)%I.

  Lemma wps_uo_init e a b f p q x y d r n m P Φ :
    uo_access e p d x n P -∗ uo_access e q r y m P -∗
    pointer_word a p -∗ pointer_word b q -∗ uo_stack f -∗ P -∗
    (uo_saved a b f n m -∗ uo_spans f d r (Z.min n m) -∗ uo_pool f -∗ P -∗
      WPs Goto (uo_entry (uo_select x y)) {{ uo_blocks e a b f, Φ }}) -∗
    WPs Goto "#0" {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros "[[#Hkx #Hdx] #Hnx] [[#Hky #Hdy] #Hny] Ha Hb [Hslots Hpool] HP Hnext".
    iEval (rewrite /named_cells /uo_common_slots !big_sepL_cons) in "Hslots".
    iDestruct "Hslots" as "(Hk & Hj & Hd & Hr & Hn & Hm & Hl & _)".
    iApply (wps_goto _ _ _ _ (uo_init_lookup _ _ _ _)). iNext. rewrite /uo_init.
    iApply (wps_uo_kind with "Hkx Ha Hk HP"). iIntros "Ha Hk HP".
    iApply (wps_uo_kind with "Hky Hb Hj HP"). iIntros "Hb Hj HP".
    iApply (wps_uo_data with "Hdx Ha Hd HP"). iIntros "Ha Hd HP".
    iApply (wps_uo_data with "Hdy Hb Hr HP"). iIntros "Hb Hr HP".
    iApply (wps_uj_save with "Hnx Ha HP Hn"). iIntros "Ha HP Hn".
    iApply (wps_uj_save with "Hny Hb HP Hm"). iIntros "Hb HP Hm".
    iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_word with "Hb") as "Hb".
    wps_bind. iApply (wp_length_minimum with "Hn Hm"). iIntros (v Hv) "Hn Hm".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hl"). iIntros "Hl".
    iApply (wps_uo_select with "Hk Hj"). iIntros "Hk Hj".
    by iApply ("Hnext" with "[$Ha $Hb $Hk $Hj $Hn $Hm] [$Hd $Hr $Hl] Hpool HP").
  Qed.
End Read.
