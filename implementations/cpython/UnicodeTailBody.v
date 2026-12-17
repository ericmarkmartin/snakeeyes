From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Text.
From SnakeEyes.CPython Require Import Payload UnicodeJoinSource UnicodeSliceSpan
  UnicodeTailFrame UnicodeTailRoute UnicodeTailRange UnicodeTailLoad UnicodeTailPosition
  UnicodeTailRead UnicodeTailChoice UnicodeTailLoop UnicodeTailCompare UnicodeTailSame.

Local Open Scope Z_scope.

Section Body.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Definition ut_view e p x s P :=
    (reads_size P (call_ptr (ut_length e) p) (character_count s) ∗
     ut_access e p x P ∗ ut_readable e p x s P)%I.

  (* This worker implements the complete Tail query. The separate
     view for each operand may borrow from the same backing resource.
     The byte comparator is only used after both endpoints agree. *)
  Theorem wp_tailmatch api e p q iv jv dv i j dir x y s t P :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j -> val_to_Z dv i32 = Some dir ->
    ul_sized (ui_class x) s ->
    fntbl_entry api (ut_body e) -∗
    ut_view e p x s P -∗ ut_view e q y t P -∗ ut_comparable e p q x y s t P -∗ P -∗
    WP search_expr api (p,q,iv,jv,dv) {{ v,
      P ∗ ⌜val_to_Z v i32 = Some (search (Tail dir) s t i j)⌝ }}.
  Proof.
    iIntros (Hi Hj Hd Hsize) "Hfn (#Hn & #Hx & #Hleft) (#Hm & #Hy & #Hright) Hcmp HP".
    have Hmax := ut_signed_length _ _ Hsize.
    iApply (wp_ut_frame _ _ _ _ _ _ _ _ _ _ _ Hi Hj Hd with "Hfn").
    iIntros (f) "Hargs Hlocals".
    iApply (wps_ut_range with "Hn Hm Hargs Hlocals HP").
    iIntros (Hwin Hlen) "Hargs Hlocals HP".
    iApply (wps_ut_load _ _ _ _ _ _ _ _ _ _ _ _ Hlen with "Hx Hy Hm Hargs Hlocals HP").
    iIntros "Hargs Hprepared HP".
    iApply (wps_ut_end _ _ _ _ _ _ _ _ _ _ _ _ _ Hmax Hwin Hlen
      with "Hleft Hright Hargs Hprepared HP").
    iIntros (Hfirst Hlast) "Hargs Hprepared HP".
    destruct (ut_equal_kind x y) eqn:Heq.
    - by iApply (wps_ut_same _ _ _ _ _ _ _ _ _ _ _ _ _ Hsize Hwin Hlen Heq
        with "Hy Hm Hcmp Hargs Hprepared HP").
    - by iApply (wps_ut_mixed _ _ _ _ _ _ _ _ _ _ _ _ _ Hmax Hwin Hfirst Hlast
        with "Hleft Hright Hargs Hprepared HP").
  Qed.
End Body.
