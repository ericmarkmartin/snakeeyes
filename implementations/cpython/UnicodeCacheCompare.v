From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen TruthDispatch Probe
  PayloadCall CFunctionClass UnicodeAppendChoice UnicodeMoveFrame UnicodeMoveCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition cache_shared (k d : loc) :=
  if bool_decide (k = NULL_loc) then bool_decide (d = NULL_loc) else bool_decide (k.2 = d.2).

Section Compare.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma read_cache_local a p api k P :
    reads_ptr P (call_ptr api p) k -∗
    reads_ptr (pointer_word a p ∗ P) (ua_local_call api a) k.
  Proof.
    iIntros "#Hget !>" (Φ) "[Ha HP] Hnext".
    rewrite /ua_local_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply ("Hget" with "HP"). iIntros "HP". by iApply ("Hnext" with "[$Ha $HP]").
  Qed.

  (* Caesium compares the numerical addresses of live allocations.
     A missing cache is tested as a null pointer instead. *)
  Lemma wp_cache_eq P k d Φ :
    (□ (⌜k ≠ NULL_loc⌝ -∗ valid_pointer P k)) -∗ valid_pointer P d -∗ P -∗
    (P -∗ Φ (i2v (bool_to_Z (cache_shared k d)) i32)) -∗
    WP BinOp (EqOp i32) PtrOp PtrOp (Val k) (Val d) {{ Φ }}.
  Proof.
    iIntros "#Hk #Hd HP Hnext".
    iAssert (loc_in_bounds d 0) as "#Hbd". { iDestruct ("Hd" with "HP") as "[$ _]". }
    rewrite /cache_shared. case_bool_decide as Hnull.
    - subst k. iApply (wp_null_left with "[] (Hnext HP)"). by iApply wp_if_precond_alloc.
    - iPoseProof ("Hk" with "[]") as "#Hlive"; first done.
      iAssert (loc_in_bounds k 0) as "#Hbk". { iDestruct ("Hlive" with "HP") as "[$ _]". }
      iApply (wp_ptr_relop with "Hbk Hbd");
        [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
      iSplit. { iDestruct ("Hlive" with "HP") as "[_ $]". }
      iSplit. { iDestruct ("Hd" with "HP") as "[_ $]". }
      iNext. by iApply "Hnext".
  Qed.

  Lemma wp_cache_ne P k d Φ :
    valid_pointer P k -∗ valid_pointer P d -∗ P -∗
    (P -∗ Φ (i2v (bool_to_Z (bool_decide (k.2 ≠ d.2))) i32)) -∗
    WP BinOp (NeOp i32) PtrOp PtrOp (Val k) (Val d) {{ Φ }}.
  Proof.
    iIntros "#Hk #Hd HP Hnext".
    iAssert (loc_in_bounds d 0) as "#Hbd". { iDestruct ("Hd" with "HP") as "[$ _]". }
    iAssert (loc_in_bounds k 0) as "#Hbk". { iDestruct ("Hk" with "HP") as "[$ _]". }
    iApply (wp_ptr_relop with "Hbk Hbd");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Hk" with "HP") as "[_ $]". }
    iSplit. { iDestruct ("Hd" with "HP") as "[_ $]". }
    iNext. by iApply "Hnext".
  Qed.

  Theorem read__PyUnicode_SHARE_UTF8 e p k d P :
    fntbl_entry (um_share e) (impl__PyUnicode_SHARE_UTF8 (um_data e) (um_cache e)) -∗
    reads_ptr P (call_ptr (um_cache e) p) k -∗ reads_ptr P (call_ptr (um_data e) p) d -∗
    (□ (⌜k ≠ NULL_loc⌝ -∗ valid_pointer P k)) -∗ valid_pointer P d -∗
    reads_flag P (call_ptr (um_share e) p) (cache_shared k d).
  Proof.
    iIntros "#Hfn #Hcache #Hdata #Hk #Hd !>" (Φ) "HP Hnext".
    iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    iAssert (pointer_word a p) with "[$Ha]" as "Ha"; first done.
    iPoseProof (read_cache_local a with "Hcache") as "#Hleft".
    iPoseProof (read_payload_word a with "Hdata") as "#Hright".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iApply ("Hleft" with "[$Ha $HP]"). iIntros "[Ha HP]". iApply wp_right_operand.
    iApply ("Hright" with "[$Ha $HP]"). iIntros "[Ha HP]".
    iApply (wp_cache_eq with "Hk Hd HP"). iIntros "HP".
    iDestruct (forget_word with "Ha") as "Ha". iApply wps_return. iFrame "Ha".
    iApply ("Hnext" with "[] HP"). by rewrite i2v_bool_Some.
  Qed.
End Compare.
