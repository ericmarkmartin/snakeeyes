From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeMoveFrame UnicodeMoveCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uin_body e :=
  impl_resize_inplace (um_error e) (um_free e) (um_realloc e) (um_set e)
    (um_set_length e) (um_write e) (um_has e) (um_share e) (um_cache e) (um_kind e).

Record uin_frame := UINFrame {
  uin_p : loc; uin_n : loc; uin_size : loc; uin_share : loc; uin_data : loc; uin_width : loc
}.

Definition uin_blocks e s :=
  indexed_blocks (uin_body e) "unicode" "length" (uin_p s) (uin_n s)
    [uin_size s; uin_share s; uin_data s; uin_width s].

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uin_args s p n :=
    (pointer_word (uin_p s) p ∗ integer_field (uin_n s) i64 n)%I.

  Definition uin_sizes s := (uin_size s ↦|it_layout i64| ∗ uin_width s ↦|it_layout i64|)%I.

  Definition uin_locals s :=
    (uin_sizes s ∗ uin_share s ↦|it_layout i32| ∗ uin_data s ↦|void*|)%I.

  Definition uin_saved s p n := (uin_args s p n ∗ uin_locals s)%I.

  Definition uin_post s Φ v :=
    (uin_p s ↦|void*| ∗ uin_n s ↦|it_layout i64| ∗ uin_locals s ∗ Φ v)%I.

  Lemma uin_finish s p n Φ v :
    uin_saved s p n -∗ Φ v -∗ uin_post s Φ v.
  Proof.
    iIntros "([Ha Hn] & Hlocals) Hout".
    iDestruct (forget_word with "Ha") as "Ha".
    iDestruct (forget_integer with "Hn") as "Hn". by iFrame.
  Qed.

  Lemma wp_uin_frame api e p nv n Φ :
    val_to_Z nv i64 = Some n ->
    fntbl_entry api (uin_body e) -∗
    (∀ s, uin_saved s p n -∗ WPs Goto "#0" {{ uin_blocks e s, uin_post s Φ }}) -∗
    WP call_index api p nv {{ Φ }}.
  Proof.
    iIntros (Hn) "Hfn Hbody".
    iApply (wp_indexed_frame (uin_body e) "unicode" "length"
      _ _ _ _ _ eq_refl eq_refl Hn with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|x [|h [|d [|k [|? ?]]]]]; try discriminate.
    set s := UINFrame a b x h d k.
    iPoseProof ("Hbody" $! s with "[Ha Hb Hlocals]") as "Hrun".
    { rewrite /uin_saved /uin_args /uin_locals /uin_sizes /s /indexed_locals /=.
      iDestruct "Hlocals" as "(Hx & Hh & Hd & Hk & _)". by iFrame. }
    iApply (wps_wand with "Hrun"). iIntros (v) "(Ha & Hb & ((Hx & Hk) & Hh & Hd) & Hout)".
    rewrite /indexed_post /indexed_locals /s /=. by iFrame.
  Qed.
End Frame.
