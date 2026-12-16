From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import Probe UnicodeUnit UnicodeJoinProbe UnicodeResizeGuard
  UnicodeResizeEntry UnicodeMoveFrame UnicodeMoveRequest UnicodeInplaceFrame
  UnicodeInplaceSlot UnicodeInplaceMath UnicodeInplaceStart UnicodeInplacePurge
  UnicodeInplaceRequest UnicodeInplaceCommit UnicodeInplaceFinish.

Local Open Scope Z_scope.

Section Inplace.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uin_allocate e p n d width shared Φ :=
    um_request e d (uin_sizeof width n) (uin_failure e Φ)
      (λ r, uin_commit e p n shared r (uin_length e p r n (uin_final e n Φ))).

  Definition uin_resize e p n Φ :=
    (∃ P d width shared, uj_value P (call_ptr (um_kind e) p) i32 (unit_kind width) ∗
      reads_flag (uin_slot p d ∗ P) (call_ptr (um_share e) p) shared ∗ uin_slot p d ∗ P ∗
      (uin_slot p d -∗ P -∗ if decide (n > uin_limit width) then uin_failure e Φ
        else uin_prepare e p shared (uin_allocate e p n d width shared Φ)))%I.

  (* Unlike the compact case, realloc targets the data buffer. The
     object's address is stable, and no tracing or reinitialization of
     the object's reference count occurs here. *)
  Theorem wp_resize_inplace api e p v n Φ :
    val_to_Z v i64 = Some n -> 0 < n ->
    fntbl_entry api (uin_body e) -∗ uin_resize e p n Φ -∗
    WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv Hn) "Hfn (%P & %d & %width & %shared & Hkind & Hshare & Hslot & HP & Hnext)".
    iApply (wp_uin_frame _ _ _ _ _ _ Hv with "Hfn"). iIntros (s) "Hs".
    iApply (wps_uin_start with "Hkind Hshare Hs Hslot HP"). iIntros "Hslot HP".
    iSpecialize ("Hnext" with "Hslot HP"). destruct (decide (n > uin_limit width)); first done.
    have Hfit : n ≤ uin_limit width by lia.
    have Hsize := proj2 (proj2 (uin_fits width n Hn Hfit)).
    iIntros "Hs". iApply (wps_uin_prepare _ _ _ _ _ _ _ _ _ Hn Hfit with "Hs Hnext").
    iIntros "Hs Halloc". iApply (wps_uin_request _ _ _ _ _ _ _ _ _ Hsize with "Hs Halloc").
    iIntros (r _) "Hs Hcommit". iApply (wps_uin_commit with "Hs Hcommit").
    iIntros "Hs Hlength". by iApply (wps_uin_finish with "Hs Hlength").
  Qed.

  Lemma uin_call e p n Φ :
    0 < n -> fntbl_entry (ur_inplace (um_resize e)) (uin_body e) -∗
    uin_resize e p n Φ -∗ ur_call (ur_inplace (um_resize e)) p n Φ.
  Proof.
    iIntros (Hn) "Hcode Hready". iIntros (v Hv).
    by iApply (wp_resize_inplace _ _ _ _ _ _ Hv Hn with "Hcode Hready").
  Qed.
End Inplace.
