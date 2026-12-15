From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length ContainerSize.
From SnakeEyes.CAPI Require Import Unary Branch ContainerSize.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps Probe SequenceCheck
  ContainerCode Payload FeatureSizes ListCells.

Local Open Scope string_scope.

Section ListSize.
  Context `{!refinedcG Σ}.

  Lemma read_PyList_Size_mut api test get_type cache get_size filename bad p n t flags :
    feature flags (1 ≪ 25) = true ->
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test impl_PyType_HasFeature -∗
    fntbl_entry get_size impl_Py_SIZE -∗ fntbl_entry cache (impl_PyList_GET_SIZE get_size) -∗
    fntbl_entry api (impl_PyList_Size filename cache test get_type bad) -∗
    reads_size ((object_type p t ∗ type_flags t flags) ∗ list_size_cell p n)
      (call_ptr api p) n.
  Proof.
    iIntros (Hflag) "#Htype #Htest #Hsize #Hcache #Hfn".
    iApply (read_checked_size _ _ "op" _ _ _ _
      (lacks_feature test get_type 25) (size_call_expr cache) with "Hfn [] []"); try done.
    - intros a. exists None, "#1", "#2". split; [done|by left].
    - iIntros "!>" (a Ha).
      iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
      iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
        with "Htest Hget") as "#Hread".
      rewrite Hflag. iApply (flag_negate _ _ true).
      iIntros "!>" (Φ) "(Ha & Hp & Hflags) HΦ".
      iApply ("Hread" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
      by iApply ("HΦ" with "[] [$Ha $Hp $Hflags]").
    - iIntros "!>" (a Ha). iApply read_size_call; first done.
      iPoseProof (read_list_size _ p n with "Hsize") as "#Hread".
      iApply (read_cached_from "list" with "Hread Hcache"). discriminate.
  Qed.
End ListSize.
