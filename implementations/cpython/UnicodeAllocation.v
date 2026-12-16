From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import BufferMethods Thread ReferenceWrappers.

Section Allocation.
  Context `{!refinedcG Σ}.

  Definition unicode_space (R : iProp Σ) (K : loc -> iProp Σ) v :=
    (⌜val_to_loc v = Some NULL_loc⌝ ∗ R ∨
      ∃ u, ⌜v = val_of_loc u ∧ u ≠ NULL_loc⌝ ∗ wp_if_precond u ∗ K u)%I.

  (* Both the UTF-8 decoder and unicode_char save PyUnicode_New's result
     and compare it to NULL. Preserve either representation of NULL. *)
  Lemma wps_unicode_space Q Ψ l v R K fail success join :
    l ↦|void*| -∗ unicode_space R K v -∗
    ((l ↦|void*| -∗ R -∗ WPs fail {{ Q, Ψ }}) ∧
     (∀ u, ⌜u ≠ NULL_loc ∧ has_layout_loc l void*⌝ -∗
       l ↦ val_of_loc u -∗ K u -∗ WPs success {{ Q, Ψ }})) -∗
    WPs (Val l <-{PtrOp} Val v;
      if{IntOp i32, join}: BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val l)) (Val NULL_loc)
      then fail else success) {{ Q, Ψ }}.
  Proof.
    iIntros "Hl Hspace Hnext".
    iDestruct "Hspace" as "[[%Hv Hfail]|Hok]".
    - iDestruct "Hnext" as "[Hnext _]".
      iApply (wps_store _ _ _ PtrOp with "Hl"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
      iIntros (Hl) "Hl". wps_bind. iApply wp_left_operand.
      iApply (wp_reference_load _ _ _ _ Hl Hv with "Hl"). iIntros "Hl".
      iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply ("Hnext" with "[Hl] Hfail"). by iApply (forget_reference _ _ _ Hl Hv with "Hl").
    - iDestruct "Hnext" as "[_ Hnext]". iDestruct "Hok" as (u [-> Hnz]) "[Htest Hsuccess]".
      iApply (wps_store _ _ _ PtrOp with "Hl"); first apply val_of_loc_n_length.
      iIntros (Hl) "Hl". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
      iApply (wp_pointer_null with "Htest"). rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hnext" $! u with "[] Hl Hsuccess").
  Qed.
End Allocation.
