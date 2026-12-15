From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import Fields TruthOps Probe RichFrame RichModel RichTypes RichDispatchCode.

Local Open Scope string_scope.

Definition rd_probe env s f :=
  (Val (rd_func f) <-{PtrOp}
    rd_field_expr env (rd_select s (rd_left f) (rd_right f)) "tp_richcompare";
   IfS (IntOp i32) (if s is Forward then Some "#2" else None)
     (nonnull (use{PtrOp} (Val (rd_func f)))%E) (Goto (rd_hit s)) (Goto (rd_miss s)))%E.

Definition rd_resume s (target : option addr) :=
  if target is Some _ then rd_hit s else rd_next s.

Section Probe.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable slots : rich_slots W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable env : rich_symbols.

  Local Notation pair := (rd_pair runtime receiver).

  Definition rd_armed f t p q i seen fn : iProp Σ :=
    (rd_args f t p q i ∗ rd_res f ↦|void*| ∗ rd_checked f ↦ rd_word seen ∗
      rd_func f ↦ val_of_loc (fn_loc fn))%I.

  Definition rd_loaded f t p q i seen target : iProp Σ :=
    match target with
    | None => rd_idle f t p q i seen
    | Some fn => rd_armed f t p q i seen fn
    end.

  Lemma read_rd_selected s f t p q i x y w :
    rd_layout f ->
    fntbl_entry (rd_type env) impl_Py_TYPE -∗ rd_slot_fields slots runtime receiver -∗
    reads_ptr (rd_args f t p q i ∗ pair p q x y w)
      (rd_field_expr env (rd_select s (rd_left f) (rd_right f)) "tp_richcompare")
      (pointer (rd_lookup slots w (rd_select s x y))).
  Proof.
    intros (_ & Ha & Hb & _). iIntros "#Htype #Hslots !>" (Φ)
      "((Ht & Ha & Hb & Hi) & Hp & Hq & Hw) Hnext".
    rewrite /rd_select. destruct (rd_reverse s).
    - iPoseProof (read_rd_slot slots runtime receiver env _ q y w Hb
        with "Htype Hslots") as "#Hread".
      iApply ("Hread" with "[$Hb $Hq $Hw]"). iIntros "(Hb & Hq & Hw)".
      by iApply ("Hnext" with "[$Ht $Ha $Hb $Hi $Hp $Hq $Hw]").
    - iPoseProof (read_rd_slot slots runtime receiver env _ p x w Ha
        with "Htype Hslots") as "#Hread".
      iApply ("Hread" with "[$Ha $Hp $Hw]"). iIntros "(Ha & Hp & Hw)".
      by iApply ("Hnext" with "[$Ht $Ha $Hb $Hi $Hp $Hq $Hw]").
  Qed.

  Lemma wps_rd_probe s f t p q i seen x y w Φ :
    rd_layout f ->
    fntbl_entry (rd_type env) impl_Py_TYPE -∗ rd_slot_fields slots runtime receiver -∗
    rd_idle f t p q i seen -∗ pair p q x y w -∗
    (let target := rd_lookup slots w (rd_select s x y) in
      rd_loaded f t p q i seen target -∗ pair p q x y w -∗
      WPs Goto (rd_resume s target) {{ rd_blocks env f, Φ }}) -∗
    WPs Goto (rd_load s) {{ rd_blocks env f, Φ }}.
  Proof.
    iIntros (Hl) "#Htype #Hslots (Hargs & Hr & Hc & Hf) HP Hnext".
    iPoseProof (read_rd_selected s f t p q i x y w Hl with "Htype Hslots") as "#Hread".
    iApply (wps_goto _ _ _ (rd_probe env s f)); first by destruct s.
    iNext. rewrite /rd_probe. wps_bind.
    iApply ("Hread" with "[$Hargs $HP]"). iIntros "[Hargs HP]".
    set target := rd_lookup slots w (rd_select s x y).
    iApply (wps_store _ _ _ PtrOp with "Hf"); first apply val_of_loc_n_length.
    iIntros (Hf) "Hf". wps_bind.
    iPoseProof (read_local _ (pointer target) Hf) as "#Hlocal".
    iPoseProof (flag_function _ _ target with "Hlocal") as "#Htest".
    iApply ("Htest" with "Hf"). iIntros (v Hv) "Hf".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct target as [fn|].
    - by iApply ("Hnext" with "[$Hargs $Hr $Hc $Hf] HP").
    - iApply (wps_goto _ _ _ (Goto (rd_next s))); first by destruct s.
      iNext. iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
      by iApply ("Hnext" with "[$Hargs $Hr $Hc $Hf] HP").
  Qed.
End Probe.
