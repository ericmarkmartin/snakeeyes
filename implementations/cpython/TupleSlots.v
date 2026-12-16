From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import PointerArray.
From SnakeEyes.CPython Require Import ArrayCopy.

Local Open Scope Z_scope.

Section Inline.
  Context `{!refinedcG Σ}.

  Fixpoint inline_space (p : loc) (n : nat) : iProp Σ :=
    match n with
    | O => emp
    | S k => p ↦|void*| ∗ inline_space (p offset{void*}ₗ 1) k
    end%I.

  Definition inline_prefix (p : loc) (n : nat) (xs : list loc) :=
    (pointer_array p 1 xs ∗
      inline_space (p offset{void*}ₗ length xs) (n - length xs))%I.

  Lemma inline_destination p n :
    copy_destination p (Z.of_nat n) (inline_prefix p n).
  Proof.
    intros pre y Hlen. rewrite /inline_prefix pointer_array_app length_app /=.
    replace (n - length pre)%nat with (S (n - (length pre + 1))) by lia.
    simpl. rewrite Nat2Z.inj_add offset_loc_offset_loc.
    iIntros "(Hpre & Hslot & Hrest)".
    iAssert (⌜has_layout_loc (p offset{void*}ₗ length pre) void*⌝)%I as %Hlayout.
    { by iDestruct "Hslot" as (v _ ?) "_". }
    iFrame "Hslot". iIntros "Hy". by iFrame.
  Qed.

  Lemma inline_start p n : inline_space p n ⊣⊢ inline_prefix p n [].
  Proof. by rewrite /inline_prefix /= offset_loc_0 Nat.sub_0_r left_id. Qed.

  Lemma inline_finish p xs :
    inline_prefix p (length xs) xs ⊣⊢ pointer_array p 1 xs.
  Proof. by rewrite /inline_prefix Nat.sub_diag /= right_id. Qed.
End Inline.
