From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells SizeDispatch SequenceCheck Payload SharedCount
  UnicodeAllocation UnicodeModifiable UnicodeResizeGuard UnicodeResizeEntry UnicodeResizeSwap
  UnicodeResizeWorker UnicodeResizeValid.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Shared.
  Context `{!refinedcG Σ}.
  Implicit Types (F : iProp Σ) (K : loc -> iProp Σ).

  Definition ur_shared_result pv p count F K v :=
    (⌜val_to_Z v i32 = Some (-1)⌝ ∗ pointer_word pv p ∗ count_words p count ∗ F ∨
      ⌜val_to_Z v i32 = Some 0⌝ ∗ count_words p (shared_step count) ∗
        ∃ r, ⌜r ≠ NULL_loc⌝ ∗ pointer_word pv r ∗ K r)%I.

  (* The copy service receives the accessor fields. It may need to
     read these fields through the original receiver. *)
  Theorem wp_client_resize_shared client api e pv p nv n typ flags old count mo dealloc F K :
    val_to_Z nv i64 = Some n -> feature flags (1 ≪ 28) = true ->
    0 < n -> old ≠ n -> 1 < count ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api e -∗
    unique_entries mo (ur_modifiable e) -∗ decrement_code (ur_dec e) dealloc -∗
    pointer_word pv p -∗ object_type p typ -∗ type_flags typ flags -∗
    unicode_length p old -∗ count_words p count -∗
    (object_type p typ -∗ type_flags typ flags -∗ unicode_length p old -∗
      ur_call (ur_copy e) p n (unicode_space F K)) -∗
    WP call_index client pv nv {{ ur_shared_result pv p count F K }}.
  Proof.
    iIntros (Hv Hflags Hn Hdiff Hcount) "Hclient Hcode Hunique Hdec Hslot Hp Hflags Hlen Hcount Hcopy".
    iApply (wp_client_resize_measured _ _ _ _ _ _ _ _ _ _ _ Hv Hflags ltac:(lia)
      with "Hclient Hcode Hslot Hp Hflags Hlen"). iIntros "Hslot Hp Hflags Hlen".
    rewrite bool_decide_eq_false_2; last done.
    rewrite /ur_changed bool_decide_eq_false_2; last lia.
    iExists (count_words p count), false. iFrame "Hcount".
    iSplitL "Hunique"; first by iApply (read_unicode_shared _ _ p count ltac:(lia) with "Hunique").
    iIntros "Hcount" (v Hv').
    iApply (wp_wand with "(Hcopy Hp Hflags Hlen [])"); first done.
    iIntros (z) "[[Hnull Hfailed]|Hok]".
    - iLeft. iFrame "Hnull". iLeft. by iFrame.
    - iDestruct "Hok" as (r [-> Hnz]) "[Hpre Hr]".
      iRight. iExists r. iFrame "Hpre". iSplit; first done.
      iExists p. iFrame "Hslot". iIntros "Hslot".
      iPoseProof (wp_shared_step _ _ _ _ Hcount with "Hdec Hcount") as "Hdrop".
      iApply (wp_wand with "Hdrop").
      iIntros (v') "Hcount". iRight. iFrame "Hcount". iSplit; first done.
      iExists r. by iFrame.
  Qed.
End Shared.
