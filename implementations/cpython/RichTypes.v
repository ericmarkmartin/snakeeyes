From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe TruthDispatch TypeChecks
  FeatureSizes RichFrame RichModel RichDispatchCode.

Local Open Scope string_scope.

Definition rd_first_test env (a b : loc) :=
  Call (Val (rd_exact env)) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E;
    receiver_type (rd_type env) b].

Definition rd_priority_test env a b :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (negative_test (rd_first_test env a b))
    (Call (Val (rd_subtype env))
      [receiver_type (rd_type env) b; receiver_type (rd_type env) a]).

Definition rd_field_expr env a name :=
  (use{PtrOp} ((receiver_type (rd_type env) a) at{struct__typeobject} name))%E.

Lemma rd_offsets :
  ly_size struct__typeobject = 416%nat /\
  offset_of (sl_members struct__typeobject) "tp_name" = Some 24%nat /\
  offset_of (sl_members struct__typeobject) "tp_richcompare" = Some 200%nat.
Proof. done. Qed.

Section Classes.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable slots : rich_slots W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable env : rich_symbols.
  Local Notation cls := (rd_class slots).

  Definition rd_pair p q x y w : iProp Σ :=
    (receiver p x ∗ receiver q y ∗ runtime w None)%I.

  (* Reopen and close each ob_type separately. Aliasing operands or
     classes do not require two copies of a field. *)
  Definition rd_classes : iProp Σ :=
    (□ ∀ p q x y w, rd_pair p q x y w -∗ ∃ R : iProp Σ,
      object_type p (cls w x) ∗ R ∗ valid_pointer R (cls w x) ∗ valid_pointer R (cls w y) ∗
      (object_type p (cls w x) -∗ R -∗ rd_pair p q x y w))%I.

  Definition rd_class_entries : iProp Σ :=
    (rd_classes ∗ fntbl_entry (rd_type env) impl_Py_TYPE ∗
      fntbl_entry (rd_exact env) (impl_Py_IS_TYPE (rd_type env)) ∗
      □ ∀ p q x y w, ⌜same_type (cls w x) (cls w y) = false⌝ -∗
        reads_flag (rd_pair p q x y w)
          (call_pair (rd_subtype env) (cls w y) (cls w x))
          (rd_subclass slots w (cls w y) (cls w x)))%I.

  Definition rd_slot_fields : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      let slot := ptr_field (cls w x) struct__typeobject "tp_richcompare"
                    (pointer (rd_lookup slots w x)) in
      object_type p (cls w x) ∗ slot ∗
      (object_type p (cls w x) -∗ slot -∗ receiver p x ∗ runtime w None))%I.

  Lemma read_rd_slot a p x w :
    has_layout_loc a void* ->
    fntbl_entry (rd_type env) impl_Py_TYPE -∗ rd_slot_fields -∗
    reads_ptr (a ↦ val_of_loc p ∗ receiver p x ∗ runtime w None)
      (rd_field_expr env a "tp_richcompare") (pointer (rd_lookup slots w x)).
  Proof.
    intros Ha. iIntros "#Htype #Hfields !>" (Φ) "(Ha & Hp & Hw) Hnext".
    iDestruct ("Hfields" with "Hp Hw") as "(Hobj & Hslot & Hclose)".
    iPoseProof (read_receiver_type _ _ p (cls w x) Ha with "Htype") as "#Hclass".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_richcompare"
      (pointer (rd_lookup slots w x)) ltac:(by eexists) with "Hclass") as "#Hread".
    iApply ("Hread" with "[Ha Hobj Hslot]"); first by iFrame.
    iIntros "[[Ha Hobj] Hslot]". iDestruct ("Hclose" with "Hobj Hslot") as "[Hp Hw]".
    by iApply ("Hnext" with "[$Ha $Hp $Hw]").
  Qed.

  Lemma read_rd_class a p q x y w :
    has_layout_loc a void* -> rd_classes -∗ fntbl_entry (rd_type env) impl_Py_TYPE -∗
    reads_ptr (a ↦ val_of_loc p ∗ rd_pair p q x y w)
      (receiver_type (rd_type env) a) (cls w x).
  Proof.
    intros Ha. iIntros "#Hfields #Htype !>" (Φ) "[Ha HP] Hnext".
    iDestruct ("Hfields" with "HP") as (R) "(Hobj & HR & _ & _ & Hclose)".
    iPoseProof (read_receiver_type _ _ p (cls w x) Ha with "Htype") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iDestruct ("Hclose" with "Hobj HR") as "HP". by iApply ("Hnext" with "[$Ha $HP]").
  Qed.

  Lemma read_rd_same a b p q x y w :
    has_layout_loc a void* -> has_layout_loc b void* -> rd_class_entries -∗
    reads_flag (a ↦ val_of_loc p ∗ b ↦ val_of_loc q ∗ rd_pair p q x y w)
      (rd_first_test env a b) (same_type (cls w x) (cls w y)).
  Proof.
    intros Ha Hb. iIntros "(#Hfields & #Htype & #His & _) !>" (Φ)
      "(Ha & Hb & Hp & Hq & Hw) Hnext".
    iPoseProof (read_local _ p Ha) as "#Hleft".
    iPoseProof (read_cast with "Hleft") as "#Harg".
    iPoseProof (read_rd_class b q p y x w Hb with "Hfields Htype") as "#Hright".
    rewrite /rd_first_test. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iApply ("Hright" with "[$Hb $Hq $Hp $Hw]"). iIntros "(Hb & Hq & Hp & Hw)".
    iDestruct ("Hfields" $! p q x y w with "[$Hp $Hq $Hw]") as (R)
      "(Hobj & HR & #Ht & #Hu & Hclose)".
    iPoseProof (read_Py_IS_TYPE _ _ p with "Ht Hu Htype His") as "#Htest".
    iApply ("Htest" with "[$Hobj $HR]"). iIntros (v Hv) "[Hobj HR]".
    iDestruct ("Hclose" with "Hobj HR") as "HP".
    by iApply ("Hnext" with "[] [$Ha $Hb $HP]").
  Qed.

  Lemma read_rd_priority a b p q x y w :
    has_layout_loc a void* -> has_layout_loc b void* -> rd_class_entries -∗
    reads_flag (a ↦ val_of_loc p ∗ b ↦ val_of_loc q ∗ rd_pair p q x y w)
      (rd_priority_test env a b) (rd_priority slots w x y).
  Proof.
    intros Ha Hb. iIntros "#Hentries".
    iPoseProof (read_rd_same a b p q x y w Ha Hb with "Hentries") as "#Heq".
    iPoseProof (flag_negate with "Heq") as "#Hne".
    rewrite /rd_priority_test /rd_priority. iApply (flag_and with "Hne").
    iIntros "!> %Hdistinct". apply Bool.negb_true_iff in Hdistinct.
    iDestruct "Hentries" as "(#Hfields & #Htype & _ & #Hsub)".
    iPoseProof (read_rd_class b q p y x w Hb with "Hfields Htype") as "#Hright".
    iPoseProof (read_rd_class a p q x y w Ha with "Hfields Htype") as "#Hleft".
    iPoseProof ("Hsub" $! p q x y w with "[]") as "#Hcall"; first done.
    iIntros "!>" (Φ) "(Ha & Hb & Hp & Hq & Hw) Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hright" with "[$Hb $Hq $Hp $Hw]"). iIntros "(Hb & Hq & Hp & Hw)".
    iApply ("Hleft" with "[$Ha $Hp $Hq $Hw]"). iIntros "[Ha HP]".
    iApply ("Hcall" with "HP"). iIntros (v Hv) "HP".
    by iApply ("Hnext" with "[] [$Ha $Hb $HP]").
  Qed.
End Classes.
