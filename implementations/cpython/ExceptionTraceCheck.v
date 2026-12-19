From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import Fields Probe TruthDispatch TypeChecks TypeOps
  ExceptionTraceFrame ExceptionTraceReturn ExceptionTraceStore ExceptionTraceClear.

Local Open Scope string_scope.

Section Check.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (P : iProp Σ).

  Definition tb_other e p q Φ :=
    if same_type q (tb_none e) then tb_clear e p (Φ (i2v 0 i32))
    else tb_reject e WrongTraceType (Φ (i2v (-1) i32)).

  Definition tb_selected e p q (is_trace : bool) Φ :=
    if is_trace then tb_store e p q (Φ (i2v 0 i32)) else tb_other e p q Φ.

  (* Compare to the None singleton only after an exact type miss. *)
  Lemma wps_tb_other e f p q P Φ :
    has_layout_loc (tb_self f) void* -> has_layout_loc (tb_arg f) void* ->
    tb_self f ↦ val_of_loc p -∗ tb_arg f ↦ val_of_loc q -∗ tb_scratch f -∗
    valid_pointer P q -∗ valid_pointer P (tb_none e) -∗ P -∗
    (P -∗ tb_other e p q Φ) -∗
    WPs Goto "#7" {{ tb_blocks e f, tb_post f Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hscratch #Hq #Hnone HP Hnext".
    iPoseProof (read_local _ q Hb) as "#Hlocal".
    iAssert (reads_ptr emp (AddrOf (Val (tb_none e))) (tb_none e)) as "#Hglobal".
    { iIntros "!>" (Ψ) "_ H". rewrite /AddrOf. iApply @wp_value. by iApply "H". }
    iPoseProof (read_type_equal with "Hq Hnone Hlocal Hglobal") as "#Htest".
    traceback_jump. wps_bind. iApply ("Htest" with "[$Hb $HP]").
    iIntros (u Hu) "(Hb & _ & HP)". iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iSpecialize ("Hnext" with "HP"). rewrite /tb_other.
    destruct (same_type q (tb_none e)).
    - by iApply (wps_tb_clear _ _ _ _ Ha with "Ha Hb Hscratch Hnext").
    - iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      by iApply (wps_tb_reject _ _ WrongTraceType with "Ha Hb Hscratch Hnext").
  Qed.

  Lemma wps_tb_type e f p q b P Φ :
    has_layout_loc (tb_self f) void* -> has_layout_loc (tb_arg f) void* ->
    tb_self f ↦ val_of_loc p -∗ tb_arg f ↦ val_of_loc q -∗ tb_scratch f -∗
    valid_pointer P q -∗ reads_flag P (call_pair (tb_check e) q (tb_type e)) b -∗
    (⌜b = false⌝ -∗ valid_pointer P (tb_none e)) -∗ P -∗
    (P -∗ tb_selected e p q b Φ) -∗
    WPs Goto "#1" {{ tb_blocks e f, tb_post f Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hscratch #Hq #Htest Hnone HP Hnext".
    traceback_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    wp_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext. rewrite /AddrOf. iApply @wp_value.
    iApply ("Htest" with "HP"). iIntros (v Hv) "HP".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct b.
    - by iApply (wps_tb_store _ _ _ _ _ Ha Hb with "Ha Hb Hscratch (Hnext HP)").
    - iApply (wps_tb_other _ _ _ _ _ _ Ha Hb with "Ha Hb Hscratch Hq [Hnone] HP Hnext").
      by iApply "Hnone".
  Qed.
End Check.
