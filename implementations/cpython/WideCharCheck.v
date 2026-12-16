From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck ContainerCode Payload
  FeatureSizes BufferMethods ReserveCells UCS4Widen WideCharFrame WideCharCall.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition wa_missing (alloc : bool) := if alloc then "#13" else "#11".
Definition wa_live (alloc : bool) := if alloc then "#14" else "#12".
Definition wa_reject (alloc : bool) := if alloc then "#11" else "#9".
Definition wa_accept (alloc : bool) := if alloc then "#12" else "#10".
Definition wa_branch alloc (status : option bool) :=
  match status with None => wa_missing alloc | Some false => wa_reject alloc | Some true => "#2" end.

Section Check.
  Context `{!refinedcG Σ}.

  Definition wa_checks e :=
    (fntbl_entry (wc_type e) impl_Py_TYPE ∗
      fntbl_entry (wc_feature e) impl_PyType_HasFeature)%I.

  Definition wc_status (h : loc) (status : option bool) : iProp Σ :=
    match status with
    | None => ⌜h = NULL_loc⌝
    | Some ok => ∃ t flags, ⌜h.2 ≠ 0 ∧ feature flags (1 ≪ 28) = ok⌝ ∗
        object_type h t ∗ type_flags t flags
    end%I.

  Lemma wps_wa_check e f alloc status h p cap Φ :
    wa_checks e -∗ wc_status h status -∗ wa_args f alloc h p cap -∗
    (wc_status h status -∗ wa_args f alloc h p cap -∗
      WPs Goto (wa_branch alloc status) {{ wa_blocks e f alloc, wa_post f alloc Φ }}) -∗
    WPs Goto "#0" {{ wa_blocks e f alloc, wa_post f alloc Φ }}.
  Proof.
    iIntros "[#Htype #Htest] Hstatus (Ha & Hb & Hx & Hy) Hnext".
    iApply (wps_goto _ _ _ (if{IntOp i32, Some "#1"}:
      BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val (wa_text f))) (Val NULL_loc)
      then Goto (wa_missing alloc) else Goto (wa_live alloc))%E); first by destruct alloc.
    iNext. wps_bind. iApply wp_left_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    destruct status as [ok|]; last first.
    { iDestruct "Hstatus" as %->. iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply ("Hnext" with "[//] [$Ha $Hb $Hx $Hy]"). }
    iDestruct "Hstatus" as (t flags [Hnz Hflag]) "[Hobj Hflags]".
    iDestruct (field_bounds with "Hobj") as "#Hbounds".
    iApply (wp_test_nonnull with "Hbounds"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Goto "#1")); first by destruct alloc. iNext.
    iApply (wps_goto _ _ _ (if{IntOp i32, Some "#2"}:
      lacks_feature (wc_feature e) (wc_type e) 28 (wa_text f)
      then Goto (wa_reject alloc) else Goto (wa_accept alloc))%E); first by destruct alloc.
    iNext. wps_bind. iDestruct "Ha" as "[%Ha Ha]".
    iPoseProof (read_receiver_type _ _ h t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 28 ltac:(done) ltac:(done) ltac:(done)
      with "Htest Hget") as "#Hread".
    iApply (flag_negate with "Hread [Ha Hobj Hflags]"); first by iFrame.
    iIntros (v Hv) "([Ha Hobj] & Hflags)". rewrite Hflag in Hv.
    iSpecialize ("Hnext" with "[Hobj Hflags] [$Ha $Hb $Hx $Hy]").
    { iExists t, flags. by iFrame. }
    { done. }
    destruct ok.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (Goto "#2")); first by destruct alloc. by iNext.
    - by iApply (wps_if _ _ _ _ _ _ _ 1).
  Qed.
End Check.
