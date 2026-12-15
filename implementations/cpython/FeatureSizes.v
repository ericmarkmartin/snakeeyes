From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length ContainerSize.
From SnakeEyes.CAPI Require Import Unary Branch ContainerSize.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps Probe SequenceCheck ContainerCode Payload.

Local Open Scope string_scope.

Definition negative_test e := BinOp (EqOp i32) (IntOp i32) (IntOp i32) (i2v 0 i32) e.
Definition lacks_feature (test get_type : loc) bit a :=
  negative_test (Call (Val test) [receiver_type get_type a; feature_bit_expr bit]).

Section CheckedPayload.
  Context `{!refinedcG Σ}.

  Lemma flag_negate P e b :
    reads_flag P e b -∗ reads_flag P (negative_test e) (negb b).
  Proof.
    iIntros "#Hflag !>" (Φ) "HP HΦ". rewrite /negative_test. wp_bind.
    iApply ("Hflag" with "HP"). iIntros (v Hv) "HP".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z b)); [done|done|]. iNext.
    iApply ("HΦ" with "[] HP"). by destruct b.
  Qed.

  Definition has_feature p bit : iProp Σ :=
    (∃ t flags, ⌜feature flags (1 ≪ bit) = true⌝ ∗ object_type p t ∗ type_flags t flags)%I.

  Lemma read_lacks_feature test get_type bit p a :
    bit ∈ i32 -> bit ∈ u64 -> int_arithop_sidecond u64 1 bit (1 ≪ bit) ShlOp ->
    has_layout_loc a void* ->
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test impl_PyType_HasFeature -∗
    reads_flag (a ↦ val_of_loc p ∗ has_feature p bit) (lacks_feature test get_type bit a) false.
  Proof.
    iIntros (Hbit Hbit' Hshift Ha) "#Htype #Hfeat".
    iApply (flag_negate _ _ true). iIntros "!>" (Φ) "[Ha HP] HΦ".
    iDestruct "HP" as (t flags Hflag) "[Hobj Hflags]".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags bit Hbit Hbit' Hshift with "Hfeat Hget") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj $Hflags]"). iIntros (v Hv) "((Ha & Hobj) & Hflags)".
    rewrite Hflag in Hv. iApply ("HΦ" with "[] [$Ha Hobj Hflags]"); first done.
    iExists t, flags. by iFrame.
  Qed.

  Lemma read_PyList_Size api test get_type cache get_size filename bad p n :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test impl_PyType_HasFeature -∗
    fntbl_entry get_size impl_Py_SIZE -∗ fntbl_entry cache (impl_PyList_GET_SIZE get_size) -∗
    fntbl_entry api (impl_PyList_Size filename cache test get_type bad) -∗
    reads_size (has_feature p 25 ∗ var_size p n) (call_ptr api p) n.
  Proof.
    iIntros "#Htype #Htest #Hsize #Hcache #Hfn".
    iApply (read_checked_size _ _ "op" _ _ _ _
      (lacks_feature test get_type 25) (size_call_expr cache) with "Hfn [] []"); try done.
    - intros a. exists None, "#1", "#2". split; [done|by left].
    - iIntros "!>" (a Ha). iApply (read_lacks_feature with "Htype Htest"); done.
    - iIntros "!>" (a Ha). iApply read_size_call; first done.
      by iApply (read_cached_size false with "Hsize Hcache").
  Qed.

  Lemma read_PyTuple_Size api test get_type get_size filename bad p n :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test impl_PyType_HasFeature -∗
    fntbl_entry get_size impl_Py_SIZE -∗
    fntbl_entry api (impl_PyTuple_Size filename test get_size get_type bad) -∗
    reads_size (has_feature p 26 ∗ var_size p n) (call_ptr api p) n.
  Proof.
    iIntros "#Htype #Htest #Hsize #Hfn".
    iApply (read_checked_size _ _ "op" _ _ _ _
      (lacks_feature test get_type 26) (size_call_expr get_size) with "Hfn [] []"); try done.
    - intros a. exists None, "#1", "#2". split; [done|by left].
    - iIntros "!>" (a Ha). iApply (read_lacks_feature with "Htype Htest"); done.
    - iIntros "!>" (a Ha). iApply read_size_call; first done.
      by iApply (read_Py_SIZE with "Hsize").
  Qed.

  Lemma read_PyBytes_Size api test get_type get_size exc format error p n :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test impl_PyType_HasFeature -∗
    fntbl_entry get_size impl_Py_SIZE -∗
    fntbl_entry api (impl_PyBytes_Size exc format error test get_size get_type) -∗
    reads_size (has_feature p 27 ∗ var_size p n) (call_ptr api p) n.
  Proof.
    iIntros "#Htype #Htest #Hsize #Hfn".
    iApply (read_checked_size _ _ "op" _ _ _ _
      (lacks_feature test get_type 27) (size_call_expr get_size) with "Hfn [] []"); try done.
    - intros a. exists (Some "#1"), "#2", "#3". split; first done.
      right. by exists "#1".
    - iIntros "!>" (a Ha). iApply (read_lacks_feature with "Htype Htest"); done.
    - iIntros "!>" (a Ha). iApply read_size_call; first done.
      by iApply (read_Py_SIZE with "Hsize").
  Qed.

  Lemma read_PyUnicode_GetLength api test get_type get_size bad p n :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test impl_PyType_HasFeature -∗
    fntbl_entry get_size impl_PyUnicode_GET_LENGTH -∗
    fntbl_entry api (impl_PyUnicode_GetLength bad test get_size get_type) -∗
    reads_size (has_feature p 28 ∗ unicode_length p n) (call_ptr api p) n.
  Proof.
    iIntros "#Htype #Htest #Hsize #Hfn".
    iApply (read_checked_size _ _ "unicode" _ _ _ _
      (lacks_feature test get_type 28) (size_call_expr get_size) with "Hfn [] []"); try done.
    - intros a. exists (Some "#1"), "#2", "#3". split; first done.
      right. by exists "#1".
    - iIntros "!>" (a Ha). iApply (read_lacks_feature with "Htype Htest"); done.
    - iIntros "!>" (a Ha). iApply read_size_call; first done.
      by iApply (read_PyUnicode_GET_LENGTH with "Hsize").
  Qed.

  Definition is_null_arg (a : loc) :=
    BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (Val NULL_loc).

  Lemma flag_valid_object a p bit :
    has_layout_loc a void* ->
    ⊢ reads_flag (a ↦ val_of_loc p ∗ has_feature p bit) (is_null_arg a) false.
  Proof.
    intros Ha. iIntros "!>" (Φ) "[Ha Hobj] HΦ".
    iAssert (loc_in_bounds p 0) as "#Hbounds".
    { iDestruct "Hobj" as (t flags _) "[H _]". by iApply (field_bounds with "H"). }
    iApply wp_left_operand. iPoseProof (read_local a p Ha) as "#Hlocal".
    iApply ("Hlocal" with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hbounds"). by iApply ("HΦ" with "[] [$Ha $Hobj]").
  Qed.

  Definition dict_counter (a : loc) :=
    (use{IntOp ssize_t} ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)))
      at{struct_dictionary} "ma_used"))%E.

  Lemma read_PyDict_Size api test get_type filename bad p n :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test impl_PyType_HasFeature -∗
    fntbl_entry api (impl_PyDict_Size filename test get_type bad) -∗
    reads_size (has_feature p 29 ∗ dict_size p n) (call_ptr api p) n.
  Proof.
    iIntros "#Htype #Htest #Hfn".
    iApply (read_checked_size _ _ "mp" _ _ _ _
      (λ a, LogicalOr (IntOp i32) (IntOp i32) i32 (is_null_arg a)
        (lacks_feature test get_type 29 a)) dict_counter with "Hfn [] []"); try done.
    - intros a. exists (Some "#1"), "#2", "#3". split; first done.
      right. by exists "#1".
    - iIntros "!>" (a Ha). iApply (flag_or _ _ _ false false with "[] []").
      + by iApply flag_valid_object.
      + iApply (read_lacks_feature with "Htype Htest"); done.
    - iIntros "!>" (a Ha). iIntros "!>" (Φ) "[Ha Hdict] HΦ".
      iPoseProof (read_local a p Ha) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Hcast".
      iApply (read_int_field _ _ _ struct_dictionary "ma_used" ssize_t n _
        ltac:(by eexists) with "Hcast Ha Hdict"). iIntros (v Hv) "Ha Hdict".
      by iApply ("HΦ" with "[] [$Ha $Hdict]").
  Qed.
End CheckedPayload.
