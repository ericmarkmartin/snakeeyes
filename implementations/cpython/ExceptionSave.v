From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CPython Require Import Fields ReserveFields ReferenceTemps
  ExceptionFieldsCode ExceptionFieldCell.

Local Open Scope string_scope.

Definition save_exception_field (a : loc) f (dst old : loc) s :=
  (Val dst <-{PtrOp} &((!{PtrOp} (Val a)) at{struct_baseexception} (exception_member f));
   Val old <-{PtrOp} use{PtrOp} (!{PtrOp} (Val dst)); s)%E.

Section Save.
  Context `{!refinedcG Σ}.

  (* The two branches of BaseException_set_tb use separate pairs of
     temporaries. Both preserve the exact bytes of the old pointer. *)
  Lemma wps_save_exception_field blocks Φ a p f dst old v s :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    dst ↦|void*| -∗ old ↦|void*| -∗ exception_cell p f v -∗
    (⌜has_layout_loc old void*⌝ -∗ ⌜has_layout_loc dst void*⌝ -∗
      a ↦|void*| -∗ dst ↦ val_of_loc (exception_addr p f) -∗ old ↦ v -∗
      exception_cell p f v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (save_exception_field a f dst old s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "Ha Hd Ho (#Hp & %Hl & %Hv & Hcell) Hnext".
    iPoseProof (read_local _ p Ha) as "#Hbase".
    iPoseProof (read_embedded _ _ _ _ _ (exception_index f) with "Hp Hbase") as "#Haddr".
    rewrite /save_exception_field. wps_bind. iApply ("Haddr" with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    destruct Hv as [q Hv].
    iApply (wps_save_value _ _ _ _ _ _ _ _ Hv Hl with "Hd Ho Hcell").
    iIntros (Ho Hd) "Hd Ho Hcell".
    iApply ("Hnext" with "[] [] Ha Hd Ho [Hcell]"); [done|done|].
    iFrame "Hp Hcell". by eauto.
  Qed.

  Lemma wps_replace_exception_field blocks Φ dst p f raw r v s :
    val_to_loc raw = Some r -> has_layout_loc dst void* -> is_Some (val_to_loc v) ->
    dst ↦ val_of_loc (exception_addr p f) -∗ exception_cell p f raw -∗
    (dst ↦|void*| -∗ exception_cell p f v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (!{PtrOp} (Val dst) <-{PtrOp} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hr Hd Hv) "Hd (#Hp & %Hl & _ & Hcell) Hnext".
    iApply (wps_replace_value _ _ _ _ _ _ _ _ Hr Hd Hl (val_to_loc_length _ Hv)
      with "Hd Hcell"). iIntros "Hd Hcell".
    iApply ("Hnext" with "Hd [Hcell]"). iFrame "Hp Hcell". done.
  Qed.
End Save.
