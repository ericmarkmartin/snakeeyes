From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ternary StackThree.
From SnakeEyes.CPython Require Import VectorFields PackedCallCode.

Local Open Scope string_scope.

Record pk_symbols := PackedCallSymbols {
  pk_type_error : loc; pk_format : loc; pk_invoke : loc; pk_report : loc
}.

Definition pk_body env e :=
  impl_PyVectorcall_Call (pk_type_error e) (pk_format e) (vc_type env) (vc_get env)
    (pk_invoke e) (vc_copy env) (pk_report e).

Record pk_frame := PackedCallFrame {
  pk_callable : loc; pk_tuple : loc; pk_keywords : loc;
  pk_vector : loc; pk_thread : loc; pk_offset : loc
}.

Definition pk_layout f :=
  has_layout_loc (pk_callable f) void* ∧ has_layout_loc (pk_tuple f) void* ∧
  has_layout_loc (pk_keywords f) void* ∧ has_layout_loc (pk_vector f) void* ∧
  has_layout_loc (pk_thread f) void*.

Definition pk_blocks env e f :=
  subst_stmt [("callable", val_of_loc (pk_callable f)); ("tuple", val_of_loc (pk_tuple f));
    ("kwargs", val_of_loc (pk_keywords f)); ("func", val_of_loc (pk_vector f));
    ("tstate", val_of_loc (pk_thread f)); ("offset", val_of_loc (pk_offset f))]
    <$> f_code (pk_body env e).

Section Frame.
  Context `{!refinedcG Σ}.

  Definition pk_params f p a k :=
    (pk_callable f ↦ val_of_loc p ∗ pk_tuple f ↦ val_of_loc a ∗ pk_keywords f ↦ val_of_loc k)%I.

  Definition pk_vars f :=
    (pk_vector f ↦|void*| ∗ pk_thread f ↦|void*| ∗ pk_offset f ↦|it_layout i64|)%I.

  Definition pk_post f (Φ : val -> iProp Σ) v :=
    (pk_callable f ↦|void*| ∗ pk_tuple f ↦|void*| ∗ pk_keywords f ↦|void*| ∗
     pk_vars f ∗ Φ v)%I.

  Lemma pk_close f t p a k Φ v :
    pk_layout f -> pk_params f p a k -∗ pk_vector f ↦|void*| -∗
    pk_thread f ↦ val_of_loc t -∗ pk_offset f ↦|it_layout i64| -∗
    Φ v -∗ pk_post f Φ v.
  Proof.
    iIntros ((Hp & Ha & Hk & _ & Ht)) "(Hp & Ha & Hk) Hfn Ht Hoff Hout".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk". by iFrame.
  Qed.

  Lemma wp_pk_frame env e api p a k (Φ : val -> iProp Σ) :
    fntbl_entry api (pk_body env e) -∗
    (∀ f, ⌜pk_layout f⌝ -∗ pk_params f p a k -∗ pk_vars f -∗
      WPs Goto "#0" {{ pk_blocks env e f, pk_post f Φ }}) -∗
    WP call_three api p (val_of_loc a) k {{ Φ }}.
  Proof.
    iIntros "Hapi Hbody".
    iApply (wp_three_frame _ "callable" "tuple" "kwargs" (pk_body env e)
      _ _ _ _ _ eq_refl eq_refl eq_refl with "Hapi").
    iIntros (b c d locals Hp Ha Hk) "Hp Ha Hk Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|g [|h [|o [|? ?]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hg & Hh & Ho & _)".
    iDestruct (heap_mapsto_layout_has_layout with "Hg") as %Hg.
    iDestruct (heap_mapsto_layout_has_layout with "Hh") as %Hh.
    iPoseProof ("Hbody" $! (PackedCallFrame b c d g h o)
      with "[] [$Hp $Ha $Hk] [$Hg $Hh $Ho]") as "Hbody".
    { iPureIntro. by repeat split. }
    iApply (wps_wand with "Hbody").
    iIntros (v) "(Hp & Ha & Hk & (Hg & Hh & Ho) & Hout)". simpl. by iFrame.
  Qed.
End Frame.
