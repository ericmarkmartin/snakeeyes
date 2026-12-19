From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CPython Require Import Fields ReserveFields ReferenceWrappers ReferenceTemps
  ExceptionFieldsCode ExceptionFieldCell.

Local Open Scope string_scope.

(* The field address is evaluated once. Py_XSETREF keeps the old
   pointer on the stack until after the new argument has been stored. *)
Definition exception_exchange base f (dst old arg dec : loc) s :=
  (Val dst <-{PtrOp} &(base at{struct_baseexception} (exception_member f));
   Val old <-{PtrOp} use{PtrOp} (!{PtrOp} (Val dst));
   !{PtrOp} (Val dst) <-{PtrOp} use{PtrOp} (Val arg);
   expr: release_local dec old; s)%E.

Section Exchange.
  Context `{!refinedcG Σ}.

  Lemma wps_exception_exchange blocks Φ (R : iProp Σ) base p f (dst old arg dec : loc) s
      prior v (Q : iProp Σ) :
    has_layout_loc arg void* -> is_Some (val_to_loc v) ->
    reads_ptr R base p -∗ R -∗ dst ↦|void*| -∗ old ↦|void*| -∗ arg ↦ v -∗
    exception_cell p f prior -∗
    (exception_cell p f v -∗ WP Call (Val dec) [Val prior] {{ _, Q }}) -∗
    (R -∗ dst ↦|void*| -∗ old ↦|void*| -∗ arg ↦|void*| -∗ Q -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (exception_exchange base f dst old arg dec s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hv) "#Hbase HR Hd Ho Ha (#Hb & %Hl & %Hprior & Hcell) Hrelease Hnext".
    destruct Hprior as [r Hr]. destruct Hv as [q Hv].
    iPoseProof (read_embedded _ _ _ _ _ (exception_index f) with "Hb Hbase") as "#Haddr".
    rewrite /exception_exchange. wps_bind. iApply ("Haddr" with "HR"). iIntros "HR".
    iApply (wps_save_value _ _ _ _ _ _ _ _ Hr Hl with "Hd Ho Hcell").
    iIntros (Ho Hd) "Hd Ho Hcell". wps_bind.
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iPoseProof (forget_reference _ _ _ Ha Hv with "Ha") as "Ha".
    iApply (wps_replace_value _ _ _ _ _ _ _ _ Hr Hd Hl (val_to_loc_length _ (ex_intro _ _ Hv))
      with "Hd Hcell"). iIntros "Hd Hcell".
    iApply (wps_release_value _ _ _ _ _ _ Q _ Hr Ho with "Ho [Hcell Hrelease]").
    - iApply "Hrelease". iFrame "Hb Hcell". by eauto.
    - iIntros "Ho HQ". by iApply ("Hnext" with "HR Hd Ho Ha HQ").
  Qed.
End Exchange.
