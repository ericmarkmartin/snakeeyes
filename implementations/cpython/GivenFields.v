From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck GivenCode.

Local Open Scope string_scope.

Record given_symbols := {
  given_type : loc;
  given_flag : loc;
  given_check : loc;
  given_subtype : loc;
  given_tuple_size : loc;
}.

Definition given_body env f :=
  impl_PyErr_GivenExceptionMatches f (given_tuple_size env) (given_check env)
    (given_flag env) (given_subtype env) (given_type env).

Definition receiver_bit env a bit :=
  Call (Val (given_flag env)) [receiver_type (given_type env) a; feature_bit_expr bit].

Definition class_arg (a : loc) :=
  UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E.

Definition class_check env a :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (Call (Val (given_check env)) [class_arg a])
    (Call (Val (given_flag env)) [class_arg a; feature_bit_expr 30]).

Section Access.
  Context `{!refinedcG Σ}.

  Definition given_checks env : iProp Σ :=
    (fntbl_entry (given_type env) impl_Py_TYPE ∗
     fntbl_entry (given_flag env) impl_PyType_HasFeature ∗
     fntbl_entry (given_check env) (impl_PyType_Check (given_flag env) (given_type env)))%I.

  (* An operation borrows one header and one flag word at a time. The
     operands can alias, including an exception matching its own class. *)
  Definition header_bit (R : iProp Σ) p bit result : iProp Σ :=
    (□ (R -∗ ∃ t flags, ⌜feature flags (1 ≪ bit) = result⌝ ∗
      object_type p t ∗ type_flags t flags ∗
      (object_type p t -∗ type_flags t flags -∗ R)))%I.

  Definition exception_bit (R : iProp Σ) p : iProp Σ :=
    (□ (R -∗ ∃ flags, ⌜feature flags (1 ≪ 30) = true⌝ ∗ type_flags p flags ∗
      (type_flags p flags -∗ R)))%I.

  Definition exception_class (R : iProp Σ) p : iProp Σ :=
    (header_bit R p 31 true ∗ exception_bit R p)%I.

  Lemma header_bounds R p bit result :
    header_bit R p bit result -∗ R -∗ loc_in_bounds p 0.
  Proof.
    iIntros "#Haccess HR". iDestruct ("Haccess" with "HR") as (t flags _) "(Hobj & _)".
    by iApply (field_bounds with "Hobj").
  Qed.

  Lemma read_header_bit env R a p bit result :
    bit ∈ i32 -> bit ∈ u64 -> int_arithop_sidecond u64 1 bit (1 ≪ bit) ShlOp ->
    has_layout_loc a void* ->
    given_checks env -∗ header_bit R p bit result -∗
    reads_flag (a ↦ val_of_loc p ∗ R) (receiver_bit env a bit) result.
  Proof.
    iIntros (Hbit Hbit' Hshift Ha) "(#Htype & #Hflag & _) #Haccess !>". iIntros (Φ) "[Ha HR] HΦ".
    iDestruct ("Haccess" with "HR") as (t flags <-) "(Hobj & Hflags & Hclose)".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags bit Hbit Hbit' Hshift with "Hflag Hget") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj $Hflags]"). iIntros (v Hv) "((Ha & Hobj) & Hflags)".
    iApply ("HΦ" with "[] [$Ha Hobj Hflags Hclose]"); first done.
    by iApply ("Hclose" with "Hobj Hflags").
  Qed.

  Lemma read_PyType_Check env R p result :
    given_checks env -∗ header_bit R p 31 result -∗
    reads_flag R (call_ptr (given_check env) p) result.
  Proof.
    iIntros "#Hchecks #Hbit !>" (Φ) "HR HΦ".
    iPoseProof "Hchecks" as "(_ & _ & #Hfn)".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_header_bit env R a p 31 result ltac:(done) ltac:(done) ltac:(done) Ha
      with "Hchecks Hbit") as "#Hread".
    iApply ("Hread" with "[$Ha $HR]"). iIntros (v Hv) "[Ha HR]". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] HR").
  Qed.

  Lemma read_exception_class env R a p :
    has_layout_loc a void* -> given_checks env -∗ exception_class R p -∗
    reads_flag (a ↦ val_of_loc p ∗ R) (class_check env a) true.
  Proof.
    iIntros (Ha) "#Hchecks [#Htype #Hdirect]".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Harg".
    iApply (flag_and _ _ _ true true).
    - iIntros "!>" (Φ) "[Ha HR] HΦ".
      iPoseProof (read_PyType_Check with "Hchecks Htype") as "#Htypecheck".
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply ("Harg" with "Ha"). iIntros "Ha".
      iApply ("Htypecheck" with "HR"). iIntros (v Hv) "HR".
      by iApply ("HΦ" with "[] [$Ha $HR]").
    - iIntros "!> _ !>" (Φ) "[Ha HR] HΦ".
      iDestruct "Hchecks" as "(_ & #Hfeat & _)".
      iDestruct ("Hdirect" with "HR") as (flags Hflags) "[Hflags Hclose]".
      iPoseProof (read_feature_bit _ _ _ p flags 30 ltac:(done) ltac:(done) ltac:(done)
        with "Hfeat Harg") as "#Hread".
      iApply ("Hread" with "[$Ha $Hflags]"). iIntros (v Hv) "[Ha Hflags]".
      rewrite Hflags in Hv. iApply ("HΦ" with "[] [$Ha Hclose Hflags]"); first done.
      by iApply "Hclose".
  Qed.
End Access.

Section Guards.
  Context `{!refinedcG Σ}.

  Lemma read_exception_pair env R a p b q :
    has_layout_loc a void* -> has_layout_loc b void* ->
    given_checks env -∗ exception_class R p -∗ exception_class R q -∗
    reads_flag ((a ↦ val_of_loc p ∗ b ↦ val_of_loc q) ∗ R)
      (LogicalAnd (IntOp i32) (IntOp i32) i32 (class_check env a) (class_check env b)) true.
  Proof.
    iIntros (Ha Hb) "#Hchecks #Hp #Hq". iApply (flag_and _ _ _ true true).
    - iPoseProof (read_exception_class _ _ _ _ Ha with "Hchecks Hp") as "#Hread".
      iApply (flag_access with "[] Hread"). iIntros "!> [[$ Hb] $]". iIntros "[$ $]". done.
    - iIntros "!> _".
      iPoseProof (read_exception_class _ _ _ _ Hb with "Hchecks Hq") as "#Hread".
      iApply (flag_access with "[] Hread"). iIntros "!> [[Ha $] $]". iIntros "[$ $]". done.
  Qed.

  Definition null_arg (a : loc) := BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E NULL_loc.

  Lemma read_null_arg a p :
    has_layout_loc a void* -> loc_in_bounds p 0 -∗
    reads_flag (a ↦ val_of_loc p) (null_arg a) false.
  Proof.
    iIntros (Ha) "#Hp !>". iIntros (Φ) "Ha HΦ".
    rewrite /null_arg. wp_bind. iApply (read_local _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hp"). by iApply ("HΦ" with "[] Ha").
  Qed.

  Lemma read_null_pair a p b q :
    has_layout_loc a void* -> has_layout_loc b void* ->
    loc_in_bounds p 0 -∗ loc_in_bounds q 0 -∗
    reads_flag (a ↦ val_of_loc p ∗ b ↦ val_of_loc q)
      (LogicalOr (IntOp i32) (IntOp i32) i32 (null_arg a) (null_arg b)) false.
  Proof.
    iIntros (Ha Hb) "#Hp #Hq". iApply (flag_or _ _ _ false false).
    - iPoseProof (read_null_arg a p Ha with "Hp") as "#Hread".
      iApply (flag_access with "[] Hread"). iIntros "!> [$ Hb]". by iIntros "$".
    - iPoseProof (read_null_arg b q Hb with "Hq") as "#Hread".
      iApply (flag_access with "[] Hread"). iIntros "!> [Ha $]". by iIntros "$".
  Qed.
End Guards.
