From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize.
From SnakeEyes.CPython Require Import ProtocolCode ReserveCells ArrayCopy TupleSlots TupleArrayFrame
  TuplePutCode StackUnpackFrame StackUnpackMask StackUnpackPair StackUnpackScan.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Step.
  Context `{!refinedcG Σ}.

  Definition su_builder f names dst m pre :=
    (number (su_i f) (length pre) ∗ su_checked f (su_valid pre) ∗
      pointer_word (su_names f) names ∗ pointer_word (su_kwstack f) dst ∗
      inline_prefix (tuple_start names) m (sr_key <$> pre) ∗
      inline_prefix dst m (sr_value <$> pre))%I.

  (* A failed flag check still reaches both retains and both stores.
     The error is handled after PyDict_Next has reached the end. *)
  Lemma wps_su_pair dict e f names dst m pre row R Φ :
    (length pre < m)%nat -> Z.of_nat m ≤ max_int i64 ->
    fntbl_entry (su_type e) ProtocolCode.impl_Py_TYPE -∗
    fntbl_entry (su_set e) impl_PyTuple_SET_ITEM -∗
    loc_in_bounds names (ly_size struct_tupleobject) -∗
    su_builder f names dst m pre -∗ pointer_word (su_key f) (sr_key row) -∗
    pointer_word (su_value f) (sr_value row) -∗ su_pair e row R -∗
    (su_builder f names dst m (pre ++ [row]) -∗ su_key f ↦|void*| -∗
      su_value f ↦|void*| -∗ R -∗ WPs Goto "#7" {{ su_blocks dict e f, Φ }}) -∗
    WPs Goto "#8" {{ su_blocks dict e f, Φ }}.
  Proof.
    iIntros (Hlt Hbound) "#Htype #Hset #Hb
      (Hi & Hmask & Hnames & Hdst & Hkeys & Hvalues) Hkey Hvalue [Hflag Hpair] Hnext".
    have Hks : (length (sr_key <$> pre) < m)%nat by rewrite length_fmap.
    have Hvs : (length (sr_value <$> pre) < m)%nat by rewrite length_fmap.
    su_jump.
    iApply (wps_su_mask with "Htype Hmask Hkey Hflag"). iIntros "Hmask Hkey Hflag".
    iSpecialize ("Hpair" with "Hflag").
    iApply (wps_su_key _ _ _ _ _ _ m (sr_key <$> pre)
      (copy_refs (su_retain e) [sr_value row] R) _ Hks
      with "Hset Hb Hnames [Hi] Hkey Hkeys Hpair"); first by rewrite length_fmap.
    iIntros "Hnames Hi Hkey Hkeys Hvalue_ref".
    iApply (wps_su_value _ _ _ _ _ _ m (sr_value <$> pre) R _
      Hvs with "Hdst [Hi] Hvalue Hvalues Hvalue_ref");
      first by rewrite !length_fmap.
    iIntros "Hdst Hi Hvalue Hvalues HR".
    iEval (rewrite length_fmap) in "Hi". iDestruct "Hi" as (v [Hi Hv]) "Hi".
    iApply (wps_increment _ _ _ _ _ (max_int i64) _ Hi Hv ltac:(lia) ltac:(done) with "Hi").
    iIntros (r Hr) "Hi".
    iApply ("Hnext" with "[Hi Hmask Hnames Hdst Hkeys Hvalues] Hkey Hvalue HR").
    rewrite /su_builder su_valid_last !fmap_app /=.
    iFrame "Hmask Hnames Hdst Hkeys Hvalues".
    rewrite length_app /= Nat2Z.inj_add. iExists r. by iFrame.
  Qed.
End Step.
