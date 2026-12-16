From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Ssize Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe TruthDispatch TypeChecks SetSize
  Payload GCHeader InitVar ObjectDropType SizeWord GCLinkFields ReserveCells ListNewCode
  ListFreelist TupleArrayFrame TuplePoolFields TupleFreeCode TuplePushFrame TuplePushCheck TuplePushIndex.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Push.
  Context `{!refinedcG Σ}.

  (* Keep the header read permissions abstract. In particular a tuple
     can enter the cache with fractional type and size fields. *)
  Lemma wp_push_reads e api p t thr interp n k S T Φ :
    0 ≤ n ->
    push_entries e api -∗
    (□ ∀ a, ⌜has_layout_loc a void*⌝ -∗
      reads_size (a ↦ val_of_loc p ∗ S) (size_call_expr (push_size e) a) n) -∗
    (□ ∀ a, ⌜has_layout_loc a void*⌝ -∗ reads_flag (a ↦ val_of_loc p ∗ T)
      (type_test (push_exact e) (push_base e) (object_arg a)) (same_type t (push_base e))) -∗
    freelist_context (push_tls e) thr interp -∗ S -∗ T -∗
    push_request e t interp p n k
      (λ v, freelist_context (push_tls e) thr interp -∗ S -∗ T -∗ Φ v) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hn) "(Hfn & _ & _ & _ & Hlists & Hget) #Hsize #Hexact Hctx HS HT Hreq".
    iApply (wp_push_frame with "Hfn"). iIntros (f Hp) "Hp Ha Hi".
    push_jump. wps_bind. iApply (wp_wand with "[Hctx Hlists Hget]").
    { by iApply (wp__Py_object_freelists_GET with "Hlists Hget Hctx"). }
    iIntros (v) "[-> Hctx]".
    iAssert (loc_in_bounds interp (ly_size ListNewCode.struct__is)) as "#Hb".
    { by iDestruct "Hctx" as "[$ _]". }
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha".
    iPoseProof ("Hsize" $! _ Hp) as "#Hread".
    wps_bind. iApply wp_left_operand. iApply ("Hread" with "[$Hp $HS]"). iIntros (u Hu) "[Hp HS]".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n = 0)) as [->|Hnz].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      push_jump. iApply wps_return. iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Hp Ha Hi".
      by iApply ("Hreq" with "Hctx HS HT").
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      push_jump. iPoseProof ("Hexact" $! _ Hp) as "#Htest".
      iApply (wps_push_index e f t interp p n k S T Φ Hp Ha ltac:(lia) with
        "Hb Hread Htest Hp Ha Hi HS HT").
      iEval (rewrite /push_request decide_False //) in "Hreq".
      rewrite /push_request decide_False; last done. iDestruct "Hreq" as "[Hk Hact]". iFrame "Hk".
      iEval (rewrite /push_action) in "Hact". rewrite /push_action. destruct (push_allowed e (n-1) k t).
      + iDestruct "Hact" as (next) "[Hspace Hnext]".
        iExists next. iFrame. iIntros "Hcells". by iApply ("Hnext" with "Hcells Hctx").
      + iIntros "Hk". by iApply ("Hact" with "Hk Hctx").
  Qed.

  Theorem wp_maybe_freelist_push e api p t thr interp n k R Φ :
    0 ≤ n -> push_entries e api -∗ valid_pointer R t -∗ valid_pointer R (push_base e) -∗
    freelist_context (push_tls e) thr interp -∗ var_size p n -∗ object_type p t -∗ R -∗
    push_request e t interp p n k
      (λ v, freelist_context (push_tls e) thr interp -∗ var_size p n -∗
        (object_type p t ∗ R) -∗ Φ v) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hn) "#Hentries #Ht #Hbase Hctx Hsize Htype HR Hrequest".
    iPoseProof "Hentries" as "(_ & #Hget & #His & #Hlength & _)".
    iApply (wp_push_reads e api p t thr interp n k (var_size p n) (object_type p t ∗ R)%I Φ Hn
      with "Hentries [] [] Hctx Hsize
      [$Htype $HR] Hrequest").
    - iIntros "!>" (a Ha). iApply (read_size_call _ _ _ _ _ Ha).
      by iApply (read_Py_SIZE with "Hlength").
    - iIntros "!>" (a Ha). iApply flag_type_test; first by iApply read_cast; iApply read_local.
      by iApply (read_Py_IS_TYPE with "Ht Hbase Hget His").
  Qed.

  Theorem wp_maybe_freelist_push_full e api p t thr interp n k R Φ :
    0 ≤ n -> push_entries e api -∗ valid_pointer R t -∗ valid_pointer R (push_base e) -∗
    freelist_context (push_tls e) thr interp -∗ size_word p n -∗ type_word p t -∗ R -∗
    push_request e t interp p n k
      (λ v, freelist_context (push_tls e) thr interp -∗ size_word p n -∗
        (type_word p t ∗ R) -∗ Φ v) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hn) "#Hentries #Ht #Hbase Hctx Hsize Htype HR Hrequest".
    iPoseProof "Hentries" as "(_ & #Hget & #His & #Hlength & _)".
    iApply (wp_push_reads e api p t thr interp n k (size_word p n) (type_word p t ∗ R)%I Φ Hn
      with "Hentries [] [] Hctx Hsize
      [$Htype $HR] Hrequest").
    - iIntros "!>" (a Ha). by iApply (read_tuple_size with "Hlength").
    - iIntros "!>" (a Ha). by iApply (read_tuple_exact with "Ht Hbase Hget His").
  Qed.
End Push.
