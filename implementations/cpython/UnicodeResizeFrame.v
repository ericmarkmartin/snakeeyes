From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell BytesConcatFrame UnicodeResizeGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record ur_frame := URFrame {
  ur_slot : loc; ur_size : loc; ur_left : loc; ur_old : loc;
  ur_empty : loc; ur_small : bc_pair; ur_duplicate : loc; ur_fresh : bc_pair; ur_moved : loc
}.

Definition ur_blocks e s :=
  indexed_blocks (ur_worker_body e) "p_unicode" "length" (ur_slot s) (ur_size s)
    [ur_old s; bc_old (ur_small s); ur_duplicate s; bc_old (ur_fresh s); ur_left s;
      ur_empty s; ur_moved s; bc_dst (ur_fresh s); bc_dst (ur_small s)].

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ur_temps s :=
    (ur_empty s ↦|void*| ∗ bc_temps (ur_small s) ∗ ur_duplicate s ↦|void*| ∗
      bc_temps (ur_fresh s) ∗ ur_moved s ↦|void*|)%I.

  Definition ur_start s pv n :=
    (pointer_word (ur_slot s) pv ∗ integer_field (ur_size s) i64 n ∗ ur_left s ↦|void*| ∗
      ur_old s ↦|it_layout i64| ∗ ur_temps s)%I.

  Definition ur_saved s pv p n :=
    (pointer_word (ur_slot s) pv ∗ integer_field (ur_size s) i64 n ∗ pointer_word (ur_left s) p ∗
      ur_old s ↦|it_layout i64|)%I.

  Definition ur_post s Φ v :=
    (ur_slot s ↦|void*| ∗ ur_size s ↦|it_layout i64| ∗ ur_left s ↦|void*| ∗
      ur_old s ↦|it_layout i64| ∗ ur_temps s ∗ Φ v)%I.

  Lemma ur_finish s pv p n Φ v :
    ur_saved s pv p n -∗ ur_temps s -∗ Φ v -∗ ur_post s Φ v.
  Proof.
    iIntros "(Ha & Hn & Hb & Ho) Htemps Hout".
    iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_word with "Hb") as "Hb".
    iDestruct (forget_integer with "Hn") as "Hn". by iFrame.
  Qed.

  Lemma wp_ur_frame api e pv nv n Φ :
    val_to_Z nv i64 = Some n ->
    fntbl_entry api (ur_worker_body e) -∗
    (∀ s, ur_start s pv n -∗ WPs Goto "#0" {{ ur_blocks e s, ur_post s Φ }}) -∗
    WP call_index api pv nv {{ Φ }}.
  Proof.
    iIntros (Hn) "Hfn Hbody".
    iApply (wp_indexed_frame (ur_worker_body e) "p_unicode" "length"
      _ _ _ _ _ eq_refl eq_refl Hn with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|o [|x [|c [|y [|p [|z [|r [|d [|f [|? ?]]]]]]]]]]; try discriminate.
    set s := URFrame a b p o z (BCPair f x) c (BCPair d y) r.
    iPoseProof ("Hbody" $! s with "[Ha Hb Hlocals]") as "Hrun".
    { rewrite /ur_start /ur_temps /bc_temps /s /indexed_locals /=.
      iDestruct "Hlocals" as "(Ho & Hx & Hc & Hy & Hp & Hz & Hr & Hd & Hf & _)".
      by iFrame. }
    iApply (wps_wand with "Hrun").
    iIntros (v) "(Ha & Hb & Hp & Ho & (Hz & [Hf Hx] & Hc & [Hd Hy] & Hr) & Hout)".
    rewrite /indexed_post /indexed_locals /s /=. by iFrame.
  Qed.
End Frame.
