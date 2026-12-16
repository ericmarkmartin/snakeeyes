From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen ReferenceWrappers
  UnicodeAllocation BytesNewFrame BytesReallocFrame BytesReallocGuard BytesRealloc
  BytesReallocDrop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition br_size_pc (copy : bool) := if copy then "#16" else "#23".

Definition br_size_next e s (copy : bool) :=
  if copy then
    (if{PtrOp, None}: use{PtrOp} (!{PtrOp} (Val (br_pv s)))
      then Goto "#17" else Goto "#18")%E
  else br_drop e s.

Section Size.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition br_decrement e pv p Φ :=
    (WP call_ptr (br_dec e) p {{ _, br_test pv Φ }})%I.

  Definition br_follow e s (copy : bool) pv n p old Φ :=
    (if copy then br_saved s pv n p old -∗ WPs Goto "#17" {{ br_blocks e s, br_post s Φ }}
     else br_decrement e pv p Φ)%I.

  (* The two growth sites both store the helper result. Only the
     nonempty shared case tests it before copying the old bytes. *)
  Definition br_allocate e s copy pv n p old Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ WP bytes_size_call (br_new e) v {{ r,
      unicode_space (br_null false pv -∗ br_decrement e pv p Φ)
        (λ q, pointer_word pv q -∗ br_follow e s copy pv n p old Φ)%I r }})%I.

  Lemma wps_br_from_size e s copy pv n p old Φ :
    br_saved s pv n p old -∗ pointer_word pv p -∗ br_allocate e s copy pv n p old Φ -∗
    WPs Goto (br_size_pc copy) {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "([Ha Hb] & Hv & Ho & Ht) Hp Halloc".
    iPoseProof (forget_word with "Hp") as "Hp".
    iApply (wps_goto _ _ _
      (!{PtrOp} (Val (br_pv s)) <-{PtrOp}
        Call (Val (bn_size (br_new e))) [use{IntOp i64} (Val (br_length s)); Val (i2v 0 i32)];
       br_size_next e s copy)%E); first by destruct copy.
    iNext. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb". iApply @wp_value.
    iApply (wp_wand with "(Halloc [])"); first done. iIntros (r) "Hresult".
    iDestruct "Hresult" as "[[%Hr Hdrop]|(%q & %Hr & Hbound & Hsuccess)]".
    - wps_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
      iApply (wps_store _ _ _ PtrOp with "Hp"); first exact (val_to_loc_length r (ex_intro _ _ Hr)).
      iIntros (Hp) "Hp". destruct copy.
      + rewrite /br_size_next. wps_bind. wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
        iApply (wp_reference_load _ _ _ _ Hp Hr with "Hp"). iIntros "Hp".
        iApply (wps_if_ptr _ _ _ _ _ _ _ Hr with "[]"); first iApply wp_if_precond_null.
        rewrite bool_decide_eq_false_2; last naive_solver. br_jump. br_jump.
        iApply (wps_br_drop e s pv n p old with "[$Ha $Hb $Hv $Ho $Ht]").
        iApply "Hdrop". iExists r. iFrame. iSplit; last done. iPureIntro. by split; [done|discriminate].
      + iApply (wps_br_drop e s pv n p old with "[$Ha $Hb $Hv $Ho $Ht]").
        iApply "Hdrop". iExists r. iFrame. iSplit; last done. iPureIntro. by split; [done|discriminate].
    - destruct Hr as [-> Hnz]. iApply (wps_word with "[] Ha Hp"); first iApply read_cursor.
      iIntros "Ha Hp". destruct copy.
      + rewrite /br_size_next. wps_bind. wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
        iApply (read_cursor with "Hp"). iIntros "Hp".
        iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc q) with "Hbound").
        rewrite bool_decide_eq_true_2; last done.
        by iApply ("Hsuccess" with "Hp [$Ha $Hb $Hv $Ho $Ht]").
      + by iApply (wps_br_drop e s pv n p old with "[$Ha $Hb $Hv $Ho $Ht] (Hsuccess Hp)").
  Qed.
End Size.
