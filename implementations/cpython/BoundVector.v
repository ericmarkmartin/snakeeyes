From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields Payload TypeCode TypeOps TruthOps ReserveFields
  BufferMethods VectorDispatchFrame VectorDictFrame MakeTpCallFrame PrependCopy
  BoundVectorLoan BoundCallCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bc_vector_body mt dict :=
  impl__PyVectorcall_Call (vk_size dict) (mt_tuple_size mt) (vk_unpack dict)
    (vk_free dict) (mt_check mt).

Definition bc_vector_call api (t fn p a k : loc) :=
  Call (Val api) [Val t; Val fn; Val p; Val a; Val k].

Section Direct.
  Context `{!refinedcG Σ}.

  Definition bc_vector_entries mt dict api size :=
    (fntbl_entry api (bc_vector_body mt dict) ∗
      fntbl_entry (mt_tuple_size mt) (impl_PyTuple_GET_SIZE size) ∗
      fntbl_entry size impl_Py_SIZE)%I.

  (* The NULL keyword test short-circuits the dictionary access.
     CPython returns the vector function's value without an additional
     _Py_CheckFunctionResult. The callee therefore owes the requested
     postcondition directly, including the exceptional case. *)
  Theorem wp__PyVectorcall_Call mt dict api size t fn p a q xs Φ :
    bc_vector_entries mt dict api size -∗ pp_tuple a q xs -∗
    bc_direct fn p a q xs Φ -∗
    WP bc_vector_call api t fn p a NULL_loc {{ Φ }}.
  Proof.
    iIntros "(Hfn & #Hsize & #Hread) (#Hb & Hlength & Hitems) Hcall".
    iApply (wp_call (val_of_loc api)
      [val_of_loc t; val_of_loc fn; val_of_loc p; val_of_loc a; val_of_loc NULL_loc] with "Hfn").
    - apply val_to_of_loc.
    - do 5 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|h ? hx ? Ht Hhx]; subst.
      inversion Hhx as [|f ? fx ? Hf Hfx]; subst.
      inversion Hfx as [|b ? bx ? Hp Hbx]; subst.
      inversion Hbx as [|c ? cx ? Ha Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hk Hdx]; subst. inversion Hdx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|args [|r [|n [|names [|? ?]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ht & Hf & Hp & Ha & Hk & _)".
      iDestruct "Hlocals" as "(Hargs & Hr & Hn & Hnames & _)".
      iExists (λ v, (h ↦|void*| ∗ f ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗
        d ↦|void*| ∗ args ↦|void*| ∗ r ↦|void*| ∗ n ↦|it_layout i64| ∗
        names ↦|void*| ∗ Φ v)%I).
      iSplitL; last first.
      { iIntros (v) "(Ht & Hf & Hp & Ha & Hk & Hargs & Hr & Hn & Hnames & Hout)".
        simpl. by iFrame. }
      vd_jump. wps_bind.
      iPoseProof (read_PyTuple_GET_SIZE _ _ a (Z.of_nat (length xs))
        with "Hread Hsize") as "#Htuple".
      iPoseProof (read_size_call _ _ _ _ _ Ha with "Htuple") as "#Hcount".
      iApply ("Hcount" with "[$Ha $Hlength]"). iIntros (v Hv) "[Ha Hlength]".
      iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hn) "Hn". wps_bind. wp_bind. wp_bind.
      iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
      wp_bind. iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      vd_jump. rewrite /AddrOf. wps_bind. iApply wp_call_bind.
      iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf".
      iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iPoseProof (read_local _ a Ha) as "#Harg".
      iPoseProof (read_cast with "Harg") as "#Hcast".
      iPoseProof (read_embedded _ _ _ struct_tupleobject "ob_item" ltac:(by eexists)
        with "Hb Hcast") as "#Haddr".
      iApply ("Haddr" with "Ha"). iIntros "Ha".
      iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
      iApply (wp_integer_cast _ _ (Z.of_nat (length xs))); first done.
      { have Hrange := val_to_Z_in_range _ _ _ Hv.
        change (-2^63 ≤ Z.of_nat (length xs) ≤ 2^63-1) in Hrange.
        change (0 ≤ Z.of_nat (length xs) ≤ 2^64-1). lia. }
      iIntros (u Hu). iApply @wp_value.
      iApply (wp_wand with "(Hcall [] [$Hb $Hlength $Hitems])"); first done.
      iIntros (out) "Hout". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
      iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
      by iFrame.
  Qed.
End Direct.
