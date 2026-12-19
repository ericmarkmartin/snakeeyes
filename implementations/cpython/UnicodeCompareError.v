From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields SizeDispatch ReserveCells ObjectDropType
  UnicodeJoinFrame UnicodeCompareCode UnicodeCompareCheck.

Local Open Scope string_scope.

Definition uo_read_name f a :=
  (use{PtrOp} (drop_type (uj_type (uo_types f)) a at{struct__typeobject} "tp_name"))%E.

Definition uo_message f a b :=
  Call (Val (uo_report f)) [(use{PtrOp} (Val (uo_exc f)))%E; AddrOf (Val (uo_fmt f));
    uo_read_name f a; uo_read_name f b].

Section TypeNames.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  (* Both reads can use the same tp_name field. *)
  Definition uo_name p name P :=
    (∃ t, □ (P -∗ object_type p t ∗ ptr_field t struct__typeobject "tp_name" name ∗
      (object_type p t -∗ ptr_field t struct__typeobject "tp_name" name -∗ P)))%I.

  Lemma read_uo_name f a p name P :
    fntbl_entry (uj_type (uo_types f)) impl_Py_TYPE -∗ uo_name p name P -∗
    reads_ptr (pointer_word a p ∗ P) (uo_read_name f a) name.
  Proof.
    iIntros "#Htype (%t & #Hloan) !>" (Φ) "[Ha HP] Hnext".
    iPoseProof (wp_Py_TYPE _ p t with "Htype") as "#Hget".
    iPoseProof (read_drop_type _ a with "Hget") as "#Hload".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_name" name ltac:(by eexists)
      with "Hload") as "#Hname".
    iDestruct ("Hloan" with "HP") as "(Hp & Hfield & Hback)".
    iApply ("Hname" with "[$Ha $Hp $Hfield]"). iIntros "((Ha & Hp) & Hfield)".
    iApply "Hnext". iFrame "Ha". by iApply ("Hback" with "Hp Hfield").
  Qed.

  (* The formatter adapter is specific to the TypeError literal. Its
     implementation must supply the caller's exception postcondition. *)
  Definition uo_rejected f p q R :=
    (∃ P exc α l r, fntbl_entry (uj_type (uo_types f)) impl_Py_TYPE ∗
      ⌜has_layout_loc (uo_exc f) void*⌝ ∗ uo_exc f ↦{α} val_of_loc exc ∗
      uo_name p l P ∗ uo_name q r P ∗ P ∗
      (P -∗ uo_exc f ↦{α} val_of_loc exc -∗
        WP Call (Val (uo_report f)) [Val exc; Val (uo_fmt f); Val l; Val r] {{ _, R }}))%I.

  Lemma wp_uo_message f a b p q R :
    pointer_word a p -∗ pointer_word b q -∗ uo_rejected f p q R -∗
    WP uo_message f a b {{ _, pointer_word a p ∗ pointer_word b q ∗ R }}.
  Proof.
    iIntros "Ha Hb (%P & %exc & %α & %l & %r & #Htype & %Hcell & Hcell & Hl & Hr & HP & Hnext)".
    iPoseProof (read_uo_name _ a with "Htype Hl") as "#Hleft".
    iPoseProof (read_uo_name _ b with "Htype Hr") as "#Hright".
    rewrite /uo_message. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    iApply ("Hleft" with "[$Ha $HP]"). iIntros "[Ha HP]".
    iApply ("Hright" with "[$Hb $HP]"). iIntros "[Hb HP]".
    iApply (wp_wand with "(Hnext HP Hcell)"). iIntros (v) "HR". by iFrame.
  Qed.
End TypeNames.
