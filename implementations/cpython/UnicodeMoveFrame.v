From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeResizeGuard UnicodeMoveCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record um_symbols := UMSymbols {
  um_resize : ur_symbols;
  um_runtime : loc; um_error : loc; um_free : loc; um_realloc : loc;
  um_data : loc; um_ascii : loc; um_set : loc; um_set_length : loc;
  um_write : loc; um_has : loc; um_cache : loc; um_init : loc; um_kind : loc;
  um_share : loc; um_inline : loc
}.

Definition um_body e :=
  impl_resize_compact (um_runtime e) (um_error e) (um_free e) (um_realloc e)
    (um_data e) (um_ascii e) (um_set e) (um_set_length e) (um_write e)
    (ur_dec (um_resize e)) (um_has e) (um_cache e) (um_init e)
    (ur_copy (um_resize e)) (um_kind e) (ur_modifiable (um_resize e)).

Record um_frame := UMFrame {
  um_p : loc; um_n : loc; um_bytes : loc; um_trace : loc; um_header : loc;
  um_copy : loc; um_hook_data : loc; um_fresh : loc; um_width : loc
}.

Definition um_blocks e s :=
  indexed_blocks (um_body e) "unicode" "length" (um_p s) (um_n s)
    [um_bytes s; um_trace s; um_header s; um_copy s; um_hook_data s; um_fresh s; um_width s].

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition um_args s p n :=
    (pointer_word (um_p s) p ∗ integer_field (um_n s) i64 n)%I.

  Definition um_pointers s :=
    (um_trace s ↦|void*| ∗ um_hook_data s ↦|void*| ∗
      um_copy s ↦|void*| ∗ um_fresh s ↦|void*|)%I.

  Definition um_sizes s :=
    (um_bytes s ↦|it_layout i64| ∗ um_header s ↦|it_layout i64| ∗
      um_width s ↦|it_layout i64|)%I.

  Definition um_saved s p n := (um_args s p n ∗ um_pointers s ∗ um_sizes s)%I.

  Definition um_post s Φ v :=
    (um_p s ↦|void*| ∗ um_n s ↦|it_layout i64| ∗ um_pointers s ∗ um_sizes s ∗ Φ v)%I.

  Lemma um_finish s p n Φ v :
    um_saved s p n -∗ Φ v -∗ um_post s Φ v.
  Proof.
    iIntros "([Ha Hb] & Hptrs & Hsizes) Hout".
    iDestruct (forget_word with "Ha") as "Ha".
    iDestruct (forget_integer with "Hb") as "Hb". by iFrame.
  Qed.

  Lemma wp_um_frame api e p nv n Φ :
    val_to_Z nv i64 = Some n ->
    fntbl_entry api (um_body e) -∗
    (∀ s, um_saved s p n -∗ WPs Goto "#0" {{ um_blocks e s, um_post s Φ }}) -∗
    WP call_index api p nv {{ Φ }}.
  Proof.
    iIntros (Hn) "Hfn Hbody".
    iApply (wp_indexed_frame (um_body e) "unicode" "length"
      _ _ _ _ _ eq_refl eq_refl Hn with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|x [|t [|h [|c [|d [|r [|k [|? ?]]]]]]]]; try discriminate.
    set s := UMFrame a b x t h c d r k.
    iPoseProof ("Hbody" $! s with "[Ha Hb Hlocals]") as "Hrun".
    { rewrite /um_saved /um_args /um_pointers /um_sizes /s /indexed_locals /=.
      iDestruct "Hlocals" as "(Hx & Ht & Hh & Hc & Hd & Hr & Hk & _)".
      by iFrame. }
    iApply (wps_wand with "Hrun").
    iIntros (v) "(Ha & Hb & (Ht & Hd & Hc & Hr) & (Hx & Hh & Hk) & Hout)".
    rewrite /indexed_post /indexed_locals /s /=. by iFrame.
  Qed.
End Frame.
