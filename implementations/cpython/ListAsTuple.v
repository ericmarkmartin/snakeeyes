From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck Payload FeatureSizes
  ListCells ListReverse ReferenceWrappers IndexedFrame SingleFrame TupleCollectCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tuple_source := TupleSource {
  ts_file : loc; ts_feature : loc; ts_size : loc; ts_type : loc; ts_bad : loc; ts_array : loc
}.

Definition as_tuple_body e :=
  impl_PyList_AsTuple (ts_file e) (ts_feature e) (ts_size e) (ts_type e) (ts_bad e) (ts_array e).

Section Conversion.
  Context `{!refinedcG Σ}.

  Definition as_tuple_entries e api : iProp Σ :=
    (fntbl_entry api (as_tuple_body e) ∗ fntbl_entry (ts_type e) impl_Py_TYPE ∗
     fntbl_entry (ts_feature e) impl_PyType_HasFeature ∗ fntbl_entry (ts_size e) impl_Py_SIZE)%I.

  (* PyList_AsTuple accepts a list subclass. It reads ob_item and ob_size
     directly, even if the Python-level type overrides iteration. *)
  Lemma wp_PyList_AsTuple e api p t flags base n Φ :
    feature flags (1 ≪ 25) = true ->
    as_tuple_entries e api -∗ object_type p t -∗ type_flags t flags -∗
    list_items p base -∗ list_size_cell p n -∗
    (∀ iv, ⌜val_to_Z iv i64 = Some n⌝ -∗
        object_type p t -∗ type_flags t flags -∗ list_items p base -∗ list_size_cell p n -∗
        WP call_index (ts_array e) base iv {{ r, ⌜is_Some (val_to_loc r)⌝ ∗ Φ r }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hflag) "(Hfn & #Htype & #Hfeat & #Hsize) Hp Hflags Hitems Hn Hnext".
    iApply (wp_single_frame (as_tuple_body e) "v" _ _ _ eq_refl eq_refl with "Hfn").
    iIntros (a locals Ha) "Ha Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|self [|ret [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hself & Hret & _)".
    single_jump.
    iPoseProof (test_list_receiver _ _ a p t flags Ha Hflag with "Htype Hfeat") as "#Htest".
    wps_bind. iApply ("Htest" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    single_jump. single_jump.
    iPoseProof (read_local a p Ha) as "#Harg". iPoseProof (read_cast with "Harg") as "#Hcast".
    wps_bind. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hself"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local self p Hm) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Harray".
    iApply ("Harray" with "[$Hm $Hitems]"). iIntros "[Hm Hitems]".
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hgetn".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hgetn") as "#Hcall".
    iApply ("Hcall" with "[$Ha $Hn]"). iIntros (iv Hi) "[Ha Hn]".
    iSpecialize ("Hnext" $! iv Hi with "Hp Hflags Hitems Hn").
    iApply (wp_wand with "Hnext"). iIntros (r) "[%Hr HΦ]".
    iApply (wps_store _ _ _ PtrOp with "Hret"); first exact (val_to_loc_length _ Hr).
    iIntros (Hb) "Hb". wps_bind. destruct Hr as [q Hq].
    iApply (wp_reference_load _ _ _ _ Hb Hq with "Hb"). iIntros "Hb".
    iApply wps_return.
    iPoseProof (forget_reference _ _ _ Hb Hq with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    rewrite /single_post /indexed_locals /=. by iFrame.
  Qed.
End Conversion.
