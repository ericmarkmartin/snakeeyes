From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length ContainerSize.
From SnakeEyes.CAPI Require Import Unary Binary Branch ContainerSize.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps TruthDispatch Probe TypeChecks
  ContainerCode Payload FeatureSizes.

Local Open Scope string_scope.

Definition type_test (api base : loc) e := Call (Val api) [e; Val base].
Definition object_arg (a : loc) := UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E.

Definition reject_nonset get_type exact subtype set frozen a :=
  let either := LogicalOr (IntOp i32) (IntOp i32) i32 in
  negative_test
    (either
      (either (either (type_test exact set (object_arg a))
                      (type_test exact frozen (object_arg a)))
              (type_test subtype set (receiver_type get_type a)))
      (type_test subtype frozen (receiver_type get_type a))).

Section Sets.
  Context `{!refinedcG Σ}.

  Lemma flag_type_test P R e p api base b :
    reads_ptr P e p -∗ reads_flag R (call_pair api p base) b -∗
    reads_flag (P ∗ R) (type_test api base e) b.
  Proof.
    iIntros "#Harg #Htest !>" (Φ) "[HP HR] HΦ".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Harg" with "HP"). iIntros "HP". iApply @wp_value.
    iApply ("Htest" with "HR"). iIntros (v Hv) "HR".
    by iApply ("HΦ" with "[] [$HP $HR]").
  Qed.

  (* PyAnySet_Check tries both exact comparisons first. The two subtype
     obligations are conditional on reaching the corresponding call. *)
  Definition set_family p set frozen subtype : iProp Σ :=
    (∃ t (R : iProp Σ) s f,
       let exact := same_type t set || same_type t frozen in
       ⌜(exact || s || f) = true⌝ ∗ object_type p t ∗ R ∗
       valid_pointer R t ∗ valid_pointer R set ∗ valid_pointer R frozen ∗
       (□ (⌜exact = false⌝ -∗ reads_flag R (call_pair subtype t set) s)) ∗
       (□ (⌜(exact || s) = false⌝ -∗ reads_flag R (call_pair subtype t frozen) f)))%I.

  Lemma read_set_guard get_type exact subtype set frozen p a :
    has_layout_loc a void* ->
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry exact (impl_Py_IS_TYPE get_type) -∗
    reads_flag (a ↦ val_of_loc p ∗ set_family p set frozen subtype)
      (reject_nonset get_type exact subtype set frozen a) false.
  Proof.
    intros Ha. iIntros "#Htype #His". iApply (flag_negate _ _ true).
    iIntros "!>" (Φ) "[Ha Hfamily] HΦ".
    iDestruct "Hfamily" as (t R s f Hmember)
      "(Hobj & HR & #Ht & #Hset & #Hfrozen & #Hs & #Hf)".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Harg".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_Py_IS_TYPE _ _ p with "Ht Hset Htype His") as "#Hset_test".
    iPoseProof (read_Py_IS_TYPE _ _ p with "Ht Hfrozen Htype His") as "#Hfrozen_test".
    iPoseProof (flag_type_test with "Harg Hset_test") as "#Hs1".
    iPoseProof (flag_type_test with "Harg Hfrozen_test") as "#Hf1".
    iPoseProof (flag_or with "Hs1 Hf1") as "#Hexact".
    iPoseProof (flag_or_if _ _ (type_test subtype set (receiver_type get_type a)) _ s
      with "Hexact []") as "#Hfirst".
    { iIntros "!> %H". iPoseProof ("Hs" with "[]") as "#Hcall"; first done.
      iPoseProof (flag_type_test with "Hget Hcall") as "#Hsub".
      iApply (flag_access with "[] Hsub"). iIntros "!> ($ & $ & $) [[$ $] $]". }
    iPoseProof (flag_or_if _ _ (type_test subtype frozen (receiver_type get_type a)) _ f
      with "Hfirst []") as "#Htest".
    { iIntros "!> %H". iPoseProof ("Hf" with "[]") as "#Hcall"; first done.
      iPoseProof (flag_type_test with "Hget Hcall") as "#Hsub".
      iApply (flag_access with "[] Hsub"). iIntros "!> ($ & $ & $) [[$ $] $]". }
    iApply ("Htest" with "[$Ha $Hobj $HR]"). iIntros (v Hv) "(Ha & Hobj & HR)".
    rewrite Hmember in Hv. iApply ("HΦ" with "[] [$Ha Hobj HR]"); first done.
    iExists t, R, s, f. by iFrame "Hobj HR Ht Hset Hfrozen Hs Hf".
  Qed.

  Lemma read_PySet_Size api get_type exact subtype set frozen filename bad size p n :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry exact (impl_Py_IS_TYPE get_type) -∗
    fntbl_entry size impl_set_len -∗
    fntbl_entry api (impl_PySet_Size frozen set filename subtype exact get_type bad size) -∗
    reads_size (set_family p set frozen subtype ∗ set_size p n) (call_ptr api p) n.
  Proof.
    iIntros "#Htype #His #Hsize #Hfn".
    iApply (read_checked_size _ _ "anyset" _ _ _ _
      (reject_nonset get_type exact subtype set frozen) (size_call_expr size) with "Hfn [] []"); try done.
    - intros a. exists (Some "#1"), "#2", "#3". split; first done.
      right. by exists "#1".
    - iIntros "!>" (a Ha). by iApply (read_set_guard with "Htype His").
    - iIntros "!>" (a Ha). iApply read_size_call; first done. by iApply (read_set_len with "Hsize").
  Qed.
End Sets.
