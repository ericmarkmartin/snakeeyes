From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe TypeChecks TruthOps TruthDispatch TypeOps
  CFunctionClass TypeModuleCode ModuleFields.

Local Open Scope string_scope.

Definition module_equal (reader m b : loc) :=
  BinOp (EqOp i32) PtrOp PtrOp
    (Call (Val reader) [(use{PtrOp} (Val m))%E]) (use{PtrOp} (Val b))%E.

Definition module_guard (reader m b : loc) :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (BinOp (NeOp i32) PtrOp PtrOp (use{PtrOp} (Val m))%E (Val NULL_loc))
    (module_equal reader m b).

Section Definitions.
  Context `{!refinedcG Σ}.

  (* Live definition pointers compare by address in Caesium. For the
     pair under comparison, that address must identify one location. *)
  Definition definition_valid (R : iProp Σ) (def : loc) (md : option loc) : iProp Σ :=
    (if md is Some q then valid_pointer R q ∗ ⌜q.2 = def.2 -> q = def⌝ else True)%I.

  Global Instance definition_valid_persistent R def md :
    Persistent (definition_valid R def md).
  Proof. destruct md; simpl; apply _. Qed.

  Definition definition_cell p md := module_word p "md_def" (default NULL_loc md).

  Lemma read_definition_field reader m p md :
    has_layout_loc m void* -> fntbl_entry reader impl__PyModule_GetDef -∗
    reads_ptr (m ↦ val_of_loc p ∗ definition_cell p md)
      (Call (Val reader) [(use{PtrOp} (Val m))%E]) (default NULL_loc md).
  Proof.
    intros Hm. iIntros "#Hreader !>" (Φ) "[Hm Hcell] Hnext".
    iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
    iPoseProof (read_module_def reader p (default NULL_loc md) with "Hreader") as "#Hread".
    iApply ("Hread" with "Hcell"). iIntros "Hcell". by iApply ("Hnext" with "[$Hm $Hcell]").
  Qed.

  Lemma read_definition_equal reader m b p def md R :
    has_layout_loc m void* -> has_layout_loc b void* ->
    fntbl_entry reader impl__PyModule_GetDef -∗
    valid_pointer R def -∗ definition_valid R def md -∗
    reads_flag ((m ↦ val_of_loc p ∗ definition_cell p md) ∗ b ↦ val_of_loc def ∗ R)
      (module_equal reader m b) (bool_decide (md = Some def)).
  Proof.
    iIntros (Hm Hb) "#Hreader #Hdef #Hmd".
    iPoseProof (read_local b def Hb) as "#Harg".
    iPoseProof (read_definition_field reader m p md Hm with "Hreader") as "#Hread".
    destruct md as [q|].
    - iDestruct "Hmd" as "[#Hq %Heq]".
      replace (bool_decide (Some q = Some def)) with (same_type q def).
      { by iApply (read_type_equal with "Hq Hdef Hread Harg"). }
      apply bool_decide_ext. split; [by intros H; rewrite (Heq H)|by intros [= ->]].
    - iIntros "!>" (Φ) "(Hpair & Hb & HR) Hnext".
      iAssert (loc_in_bounds def 0) as "#Hbounds". { iDestruct ("Hdef" with "HR") as "[$ _]". }
      iDestruct (loc_in_bounds_has_alloc_id with "Hbounds") as %[id Hid].
      rewrite /module_equal. iApply wp_left_operand.
      iApply ("Hread" with "Hpair"). iIntros "Hpair".
      iApply wp_right_operand. iApply ("Harg" with "Hb"). iIntros "Hb".
      iApply (wp_null_left with "[]"); first by iApply wp_if_precond_alloc.
      rewrite (bool_decide_false (def = NULL_loc)); last by intros ->.
      iApply ("Hnext" with "[] [$Hpair $Hb $HR]"). by rewrite i2v_bool_Some bool_decide_false.
  Qed.

  Lemma read_module_guard reader m b p def md R :
    has_layout_loc m void* -> has_layout_loc b void* ->
    fntbl_entry reader impl__PyModule_GetDef -∗
    valid_pointer R def -∗ definition_valid R def md -∗
    reads_flag ((m ↦ val_of_loc p ∗ definition_cell p md) ∗ b ↦ val_of_loc def ∗ R)
      (module_guard reader m b) (bool_decide (md = Some def)).
  Proof.
    iIntros (Hm Hb) "#Hreader #Hdef #Hmd".
    rewrite /module_guard -[bool_decide _]andb_true_l. iApply flag_and.
    - iIntros "!>" (Φ) "((Hm & Hcell) & Hb & HR) Hnext".
      iDestruct (field_bounds with "Hcell") as "#Hbound".
      iPoseProof (read_local m p Hm) as "#Hread".
      iPoseProof (flag_in_bounds with "Hbound Hread") as "#Htest".
      iApply ("Htest" with "Hm"). iIntros (v Hv) "Hm".
      by iApply ("Hnext" with "[] [Hcell Hm Hb HR]"); last iFrame.
    - iIntros "!> _". by iApply (read_definition_equal _ _ _ _ _ _ _ Hm Hb with "Hreader Hdef Hmd").
  Qed.

  Lemma read_missing_module reader m b :
    has_layout_loc m void* ->
    ⊢ reads_flag (m ↦ val_of_loc NULL_loc) (module_guard reader m b) false.
  Proof.
    intros Hm. rewrite /module_guard /LogicalAnd.
    iIntros "!>" (Φ) "Hm Hnext". wp_bind.
    iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm". wp_bind.
    iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
    rewrite bool_decide_false; last by intros H; apply H.
    iApply (wp_if_int _ _ _ _ _ _ (i2v_bool_Some _ _)).
    iApply @wp_value. by iApply ("Hnext" with "[] Hm").
  Qed.
End Definitions.
