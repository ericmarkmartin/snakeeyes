From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells TruthOps TruthDispatch Probe FeatureSizes
  Payload PayloadCall UnicodeJoinProbe UnicodeAppendChoice UnicodeMoveFrame UnicodeMoveCode
  UnicodeCacheCompare.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition cache_separate inline (k d : loc) :=
  negb inline && bool_decide (k ≠ NULL_loc) && bool_decide (k.2 ≠ d.2).

Definition um_cache_check e (a : loc) :=
  ((negative_test (size_call_expr (um_inline e) a) &&{IntOp i32, IntOp i32, i32}
      nonnull (ua_local_call (um_cache e) a)) &&{IntOp i32, IntOp i32, i32}
    (ua_local_call (um_cache e) a !={PtrOp, PtrOp, i32} size_call_expr (um_data e) a))%E.

Section Separate.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  (* The short-circuit tests avoid the cache field entirely on
     compact ASCII and the data accessor on an empty cache. *)
  Definition um_cache_access e p inline k d P :=
    (reads_flag P (call_ptr (um_inline e) p) inline ∗
      □ (⌜inline = false⌝ -∗ reads_ptr P (call_ptr (um_cache e) p) k ∗
          □ (⌜k ≠ NULL_loc⌝ -∗ valid_pointer P k ∗ valid_pointer P d ∗
            reads_ptr P (call_ptr (um_data e) p) d)))%I.

  Lemma read_cache_check e a p inline k d P :
    um_cache_access e p inline k d P -∗
    reads_flag (pointer_word a p ∗ P) (um_cache_check e a) (cache_separate inline k d).
  Proof.
    iIntros "[#Hinline #Haccess]". rewrite /cache_separate /um_cache_check.
    iApply flag_and.
    - iApply flag_and.
      + iApply flag_negate. by iApply read_uj_value.
      + iIntros "!> %Hnon". apply negb_true_iff in Hnon.
        iPoseProof ("Haccess" with "[]") as "[#Hget #Hlive]"; first done.
        iPoseProof (read_cache_local a with "Hget") as "#Hcache".
        iIntros "!>" (Φ) "[Ha HP] Hnext". rewrite /nonnull. iApply wp_left_operand.
        iApply ("Hcache" with "[$Ha $HP]"). iIntros "[Ha HP]".
        destruct (decide (k = NULL_loc)) as [->|Hk].
        { iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
          iApply ("Hnext" with "[] [$Ha $HP]"). by rewrite i2v_bool_Some. }
        iDestruct ("Hlive" with "[]") as "[#Hk _]"; first done.
        iAssert (loc_in_bounds k 0) as "#Hb". { iDestruct ("Hk" with "HP") as "[$ _]". }
        iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
        iApply ("Hnext" with "[] [$Ha $HP]"). by rewrite i2v_bool_Some.
    - iIntros "!> %Hboth". apply andb_true_iff in Hboth as [Hnon Hk].
      apply negb_true_iff in Hnon. apply bool_decide_eq_true_1 in Hk.
      iPoseProof ("Haccess" with "[]") as "[#Hget #Hlive]"; first done.
      iPoseProof ("Hlive" with "[]") as "(#Hk & #Hd & #Hdata)"; first done.
      iPoseProof (read_cache_local a with "Hget") as "#Hcache".
      iPoseProof (read_payload_word a with "Hdata") as "#Hbase".
      iIntros "!>" (Φ) "[Ha HP] Hnext". iApply wp_left_operand.
      iApply ("Hcache" with "[$Ha $HP]"). iIntros "[Ha HP]". iApply wp_right_operand.
      iApply ("Hbase" with "[$Ha $HP]"). iIntros "[Ha HP]".
      iApply (wp_cache_ne with "Hk Hd HP"). iIntros "HP".
      iApply ("Hnext" with "[] [$Ha $HP]"). by rewrite i2v_bool_Some.
  Qed.

  Theorem read__PyUnicode_HAS_UTF8_MEMORY e p inline k d P :
    fntbl_entry (um_has e) (impl__PyUnicode_HAS_UTF8_MEMORY
      (um_data e) (um_inline e) (um_cache e)) -∗ um_cache_access e p inline k d P -∗
    reads_flag P (call_ptr (um_has e) p) (cache_separate inline k d).
  Proof.
    iIntros "#Hfn #Haccess !>" (Φ) "HP Hnext".
    iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    iAssert (pointer_word a p) with "[$Ha]" as "Ha"; first done.
    iPoseProof (read_cache_check e a with "Haccess") as "#Hread".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply ("Hread" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    iDestruct (forget_word with "Ha") as "Ha". iApply wps_return.
    iFrame "Ha". by iApply ("Hnext" with "[] HP").
  Qed.
End Separate.
