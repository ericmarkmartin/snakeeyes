From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen UnicodeResizeEntry
  UnicodeMoveFrame UnicodeInplaceFrame UnicodeInplaceSlot UnicodeInplaceRequest.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Commit.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Definition uin_updated s p n r :=
    (uin_args s p n ∗ uin_sizes s ∗ uin_share s ↦|it_layout i32| ∗
      pointer_word (uin_data s) r)%I.

  Definition uin_commit e p n (shared : bool) r R :=
    (loc_in_bounds p 64 ∗ (p +ₗ 56) ↦|void*| ∗
      (uin_slot p r -∗ if shared then
        ur_call (um_set_length e) p n (λ _, WP call_pair (um_set e) p r {{ _, R }})
      else R))%I.

  (* Publish the data buffer first, then rebase a shared UTF-8
     view. Both stores use the new size and address. *)
  Lemma wps_uin_commit e s p n r shared R Φ :
    uin_reallocated s p n r shared -∗ uin_commit e p n shared r R -∗
    (uin_updated s p n r -∗ R -∗ WPs Goto "#4" {{ uin_blocks e s, uin_post s Φ }}) -∗
    WPs Goto "#3" {{ uin_blocks e s, uin_post s Φ }}.
  Proof.
    iIntros "([Ha Hn] & Hsizes & Hh & Hd) (#Hb & Hroom & Hcommit) Hnext".
    indexed_jump. iApply (wps_uin_slot with "Ha Hd Hb Hroom").
    iIntros "Ha Hd Hslot". iSpecialize ("Hcommit" with "Hslot").
    wps_bind. iApply (wp_read_integer with "Hh"). iIntros (v Hv) "Hh".
    iDestruct (forget_integer with "Hh") as "Hh".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct shared; indexed_jump.
    - wps_bind. iApply (wp_ur_local_call with "Ha Hn Hcommit"). iIntros (z) "Ha Hn Hptr".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (read_cursor with "Ha"). iIntros "Ha".
      iApply (read_cursor with "Hd"). iIntros "Hd".
      iApply (wp_wand with "Hptr"). iIntros (x) "HR".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply ("Hnext" with "[$Ha $Hn $Hsizes $Hh $Hd] HR").
    - by iApply ("Hnext" with "[$Ha $Hn $Hsizes $Hh $Hd] Hcommit").
  Qed.
End Commit.
