From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import VectorDictFrame MakeTpCallFrame BoundCallCode.

Local Open Scope string_scope.

(* Both tp_call dispatchers share their recursion service, diagnostic
   string, type reader and result checker. Only this one takes a tuple
   already owned by its caller. *)
Definition bc_body mt dict vector :=
  impl__PyObject_Call (mt_message mt) (vk_function dict) (mt_type mt) vector
    (mt_check mt) (mt_enter mt) (mt_leave mt) (mt_invalid mt).

Definition bc_call api (t p a k : loc) :=
  Call (Val api) [Val t; Val p; Val a; Val k].

Record bc_frame := BoundCallFrame {
  bc_thread : loc; bc_callable : loc; bc_tuple : loc; bc_keywords : loc;
  bc_result : loc; bc_slot : loc; bc_vector : loc
}.

Definition bc_layout f :=
  has_layout_loc (bc_thread f) void* ∧ has_layout_loc (bc_callable f) void* ∧
  has_layout_loc (bc_tuple f) void* ∧ has_layout_loc (bc_keywords f) void*.

Definition bc_blocks mt dict vector f :=
  subst_stmt [("tstate", val_of_loc (bc_thread f)); ("callable", val_of_loc (bc_callable f));
    ("args", val_of_loc (bc_tuple f)); ("kwargs", val_of_loc (bc_keywords f));
    ("result", val_of_loc (bc_result f)); ("call", val_of_loc (bc_slot f));
    ("vector_func", val_of_loc (bc_vector f))] <$> f_code (bc_body mt dict vector).

Section Frame.
  Context `{!refinedcG Σ}.

  Definition bc_params f t p a k :=
    (bc_thread f ↦ val_of_loc t ∗ bc_callable f ↦ val_of_loc p ∗
     bc_tuple f ↦ val_of_loc a ∗ bc_keywords f ↦ val_of_loc k)%I.

  Definition bc_inputs f :=
    (bc_thread f ↦|void*| ∗ bc_callable f ↦|void*| ∗
     bc_tuple f ↦|void*| ∗ bc_keywords f ↦|void*|)%I.

  Definition bc_vars f :=
    (bc_result f ↦|void*| ∗ bc_slot f ↦|void*| ∗ bc_vector f ↦|void*|)%I.

  Definition bc_post f (Φ : val -> iProp Σ) r :=
    (bc_inputs f ∗ bc_vars f ∗ Φ r)%I.

  Lemma bc_forget f t p a k : bc_layout f -> bc_params f t p a k -∗ bc_inputs f.
  Proof.
    iIntros ((Ht & Hp & Ha & Hk)) "(Ht & Hp & Ha & Hk)".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk". by iFrame.
  Qed.

  Lemma wp_bc_frame mt dict vector api t p a k (Φ : val -> iProp Σ) :
    fntbl_entry api (bc_body mt dict vector) -∗
    (∀ f, ⌜bc_layout f⌝ -∗ bc_params f t p a k -∗ bc_vars f -∗
      WPs Goto "#0" {{ bc_blocks mt dict vector f, bc_post f Φ }}) -∗
    WP bc_call api t p a k {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api)
      [val_of_loc t; val_of_loc p; val_of_loc a; val_of_loc k] with "Hfn").
    - apply val_to_of_loc.
    - do 4 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|u ? ux ? Hu Hux]; subst.
      inversion Hux as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst. inversion Hdx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|r [|g [|v [|? ?]]]]; try discriminate.
      iDestruct "Hargs" as "(Hu & Hb & Hc & Hd & _)".
      iDestruct "Hlocals" as "(Hr & Hg & Hv & _)".
      set f := BoundCallFrame u b c d r g v.
      iExists (bc_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] [$Hu $Hb $Hc $Hd] [$Hr $Hg $Hv]").
        iPureIntro. by repeat split.
      + iIntros (ret) "((Hu & Hb & Hc & Hd) & (Hr & Hg & Hv) & Hpost)".
        simpl. by iFrame.
  Qed.
End Frame.
