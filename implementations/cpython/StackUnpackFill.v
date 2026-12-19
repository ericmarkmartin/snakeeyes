From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Ssize PointerArray.
From SnakeEyes.CPython Require Import ProtocolCode ReserveCells TupleArrayFrame TupleSlots
  TupleNewFrame TuplePutCode TuplePut VectorOneFrame PrependMemory StackUnpackFrame
  StackUnpackStart StackUnpackSpace StackUnpackScan StackUnpackStep StackUnpackWalk
  StackUnpackControl StackUnpackExit.

Local Open Scope Z_scope.

Section Fill.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The callback and the bad-key cleanup both receive the exact filled
     array, including the keyword values, and all entries of kwnames. *)
  Definition su_filled dict e t slot names xs rows Φ :=
    (∀ array bytes, loc_in_bounds array 0 -∗
      pp_ticket token (array offset{void*}ₗ (-1)) (length xs + length rows) -∗
      oa_scratch (array offset{void*}ₗ (-1)) bytes -∗
      pointer_array array 1 (xs ++ (sr_value <$> rows)) -∗
      pointer_array (tuple_start names) 1 (sr_key <$> rows) -∗
      su_outcome dict e t slot array names (length xs) (su_valid rows) Φ)%I.

  Lemma su_prefix_done dst rows (field : su_row -> loc) :
    inline_prefix dst (length rows) (field <$> rows) ⊣⊢
      pointer_array dst 1 (field <$> rows).
  Proof. by rewrite -inline_finish length_fmap. Qed.

  Lemma wps_su_fill_rows dict e t src k slot xs rows Φ names :
    Z.of_nat (length rows) ≤ max_int i64 ->
    fntbl_entry (su_type e) ProtocolCode.impl_Py_TYPE -∗
    fntbl_entry (su_set e) impl_PyTuple_SET_ITEM -∗
    loc_in_bounds names (ly_size struct_tupleobject) -∗
    tuple_cleared names (Z.of_nat (length rows)) -∗
    su_scan e k rows 0 (su_filled dict e t slot names xs rows Φ) -∗
    su_positioned token dict e t src k slot xs (length rows) Φ names.
  Proof.
    intros Hfit. iIntros "#Htype #Hset #Hbound Htuple Hscan" (f array bytes)
      "((Ht & Ha & Hn & Hk & Ho) & Hm & Hmax & Hnames & Hstack)
       (Hi & Hp & Hj & Hkey & Hmask & Hkw & Hvalue)
       #Harr #Hdst Hticket Hword Hpos Hvalues".
    iApply (wps_su_initialize _ _ _ array (length xs)
      with "Hdst Hstack Hn Hkw Hp Hi Hmask").
    iIntros "Hstack Hn Hkw Hp Hi Hmask".
    iPoseProof (tuple_begin_fill with "Htuple") as "Hkeys".
    iEval (rewrite inline_start) in "Hvalues".
    iApply (wps_su_walk dict e f k names (su_kw_at array (length xs)) (length rows) [] rows 0
      _ _ eq_refl Hfit with "Htype Hset Hbound Hk Hp Hkey Hvalue
        [$Hi $Hmask $Hnames $Hkw $Hkeys $Hvalues] Hscan").
    iIntros "Hk Hp Hkey Hvalue (Hi & Hmask & Hnames & Hkw & Hkeys & Hvalues) Hfilled".
    iApply (wps_su_choose with "Hmask"). iIntros "Hmask".
    iPoseProof (number_layout with "Hi") as "Hi".
    iPoseProof (forget_word with "Hkw") as "Hkw".
    iApply (wps_su_exit dict e f t src k slot (length xs) array names (su_valid rows)
      with "[Ht Ha Hn Hk Ho Hm Hmax Hnames Hstack] [$Hi $Hp $Hj $Hkey $Hmask $Hkw $Hvalue]").
    - by iFrame.
    - iApply ("Hfilled" with "Harr Hticket Hword [Hpos Hvalues] [Hkeys]").
      + rewrite pointer_array_app. iFrame "Hpos".
        by iApply su_prefix_done.
      + by iApply su_prefix_done.
  Qed.
End Fill.
