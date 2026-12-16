From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeRecord UnicodeExtent UnicodeCloneSpan
  UnicodeNewFrame UnicodeAllocator UnicodePayload UnicodeJoinFrame UnicodeJoinSource
  UnicodeJoinMaximum UnicodeJoinCopy UnicodeJoinSources UnicodeCopyBytes UnicodeCopyViews UnicodeCopyAt.

Local Open Scope Z_scope.

Lemma uj_widths x y :
  class_kind (ui_class x) = class_kind (ui_class y) ->
  class_kind (uj_class x y) = class_kind (ui_class x) ∧
  class_kind (uj_class x y) = class_kind (ui_class y).
Proof. intros Hw. rewrite /uj_class join_width Hw Z.max_id. done. Qed.

Lemma cc_payload_offset r c i :
  cc_cursor r c i = new_start r c +ₗ Z.of_nat (payload_bytes c (Z.of_nat i)).
Proof. rewrite /cc_cursor /cc_at payload_length; [done|lia]. Qed.

Lemma uj_payload_sum c n m :
  payload_bytes c (Z.of_nat (n + m)) =
    (payload_bytes c (Z.of_nat n) + payload_bytes c (Z.of_nat m))%nat.
Proof.
  apply Nat2Z.inj. rewrite (Nat2Z.inj_add (payload_bytes _ _) _) !payload_length; lia.
Qed.

Section Pair.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R : iProp Σ).

  (* Split the fresh destination in byte units. Both calls receive
     an offset in characters and the same full initialized header. *)
  Lemma wp_uj_both_same u e links r p q x y new R :
    class_kind (ui_class x) = class_kind (ui_class y) ->
    uj_count x y ≤ allocation_limit (uj_class x y) ->
    cc_entries (uj_copy u) e links x (uj_class x y) -∗
    cc_entries (uj_copy u) e links y (uj_class x y) -∗
    uj_sources p q x y -∗
    new_owner token new r (uj_class x y) (uj_count x y) -∗
    (uj_sources p q x y -∗ unicode_record token new r (uj_class x y) (uj_count x y)
      (ui_bytes x ++ ui_bytes y) -∗ R) -∗
    uj_both u r p q (ui_count x) (ui_count y) R.
  Proof.
    iIntros (Hsame Hfit) "Hfirst Hsecond [Hx Hy] Howner Hnext".
    have [Hleft Hright] := uj_widths _ _ Hsame.
    iAssert (⌜ui_shape x ∧ ui_shape y⌝)%I as %[[ _ [_ Hx]] [_ [_ Hy]]].
    { iSplit; [by iDestruct "Hx" as "[$ _]"|by iDestruct "Hy" as "[$ _]"]. }
    rewrite /payload_bytes -Hleft in Hx. rewrite /payload_bytes -Hright in Hy.
    have Htotal : length (ui_bytes x ++ ui_bytes y) =
        payload_bytes (uj_class x y) (uj_count x y).
    { rewrite length_app Hx Hy /uj_count uj_payload_sum. done. }
    iDestruct (unicode_owner_contents with "Howner") as (old)
      "(Hticket & Hrecord & %Hold & Hraw)".
    rewrite -Htotal length_app in Hold.
    set a := take (length (ui_bytes x)) old.
    set b := drop (length (ui_bytes x)) old.
    have Hsplit : old = a ++ b by rewrite /a /b take_drop.
    have Ha : length a = length (ui_bytes x) by rewrite /a length_take; lia.
    have Hb : length b = length (ui_bytes y) by rewrite /b length_drop; lia.
    have Hzero : cc_cursor r (uj_class x y) 0 = new_start r (uj_class x y).
    { by rewrite /cc_cursor /cc_at Nat2Z.inj_0 Z.mul_0_r shift_loc_0. }
    have Hoffset : cc_cursor r (uj_class x y) (ui_count x) =
        new_start r (uj_class x y) +ₗ Z.of_nat (length (ui_bytes x)).
    { by rewrite cc_payload_offset Hx. }
    iEval (rewrite Hsplit heap_mapsto_app Ha) in "Hraw".
    iDestruct "Hraw" as "[Ha Hb]".
    iApply (wp_uj_copy_same u e links r 0 p x _ _ a _ Hleft Hfit
      ltac:(rewrite /uj_count /ui_length; lia) Ha with "Hfirst Hx Hrecord [Ha]").
    { by rewrite Hzero. }
    iIntros "Hx Hrecord Ha".
    iApply (wp_uj_copy_same u e links r (ui_count x) q y _ _ b _ Hright Hfit
      ltac:(rewrite /uj_count /ui_length; lia) Hb with "Hsecond Hy Hrecord [Hb]").
    { by rewrite Hoffset. }
    iIntros "Hy Hrecord Hb".
    iApply ("Hnext" with "[$Hx $Hy] [Hticket Hrecord Ha Hb]").
    iFrame "Hticket Hrecord". iSplit; first done.
    by rewrite heap_mapsto_app -Hoffset -{1}Hzero; iFrame.
  Qed.
End Pair.
