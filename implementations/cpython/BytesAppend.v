From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Unary BufferAccess.
From SnakeEyes.CPython Require Import Payload ReserveCells Increment CountWord ByteArrayConcatFrame
  ByteArrayConcatLength ByteArrayConcatGet BytesConcatFrame BytesConcatGuard BytesAppendFrame
  BytesAppendLength BytesAppendError BytesAppendGet BytesAppendResize.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Append.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ).

  (* The export supplies a fresh read of *pv and chooses the actual
     object to measure. It need not preserve the original pointer. *)
  Definition ip_ready e view pv Φ :=
    (∃ p n m S, reads_size S (call_ptr (bc_size e) p) (Z.of_nat n) ∗
      pointer_word pv p ∗ S ∗ ac_length view (Z.of_nat m) ∗
      (pointer_word pv p -∗ S -∗
       if bool_decide (Z.of_nat (n + m) > max_int i64)
       then ac_length view (Z.of_nat m) -∗
         WP Call (Val (ac_oom (bc_buffers e))) [] {{ _, ip_error e view pv Φ }}
       else ip_resize e view pv n m Φ))%I.

  Lemma wps_ip_ready e s pv Φ :
    ip_waiting s pv -∗ ip_ready e (bc_view s) pv Φ -∗
    WPs Goto "#22" {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Hw (%p & %n & %m & %S & Hread & Hp & HS & Hm & Hnext)".
    iApply (wps_ip_measure with "Hread Hw Hp HS Hm"). iIntros "Hs Hp HS Hm".
    iSpecialize ("Hnext" with "Hp HS"). rewrite /ip_limit.
    case_bool_decide as Hlimit.
    - by iApply (wps_ip_overflow with "Hs (Hnext Hm)").
    - iApply (wps_ip_resize with "Hs Hm Hnext"). lia.
  Qed.

  Lemma wp_PyBytes_Concat_in_place api e pv p q R Φ :
    fntbl_entry api (bc_body e) -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    bc_exact_read e p R true -∗ pointer_word pv p -∗ loc_in_bounds q 0 -∗
    low_count p 1 -∗ upper_half p -∗ R -∗
    (∀ view, pointer_word pv p -∗ low_count p 1 -∗ upper_half p -∗ R -∗
      view_space view -∗ ac_acquire (bc_buffers e) q view
        (ip_ready e view pv Φ) (ip_rejected e view pv q Φ)) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hcount Htype Hp Hq Hlo Hhi HR Hget".
    iApply (wp_ip_visit with "Hfn Hcount Htype Hp Hq Hlo Hhi HR").
    iIntros (s) "Hp Hlo Hhi HR Hview".
    iApply (wp_wand with "(Hget Hp Hlo Hhi HR Hview)").
    iIntros (v) "(%n & %Hv & Hcase)". iExists n. iSplit; first done.
    case_bool_decide; first done. iIntros "Hw". by iApply (wps_ip_ready with "Hw Hcase").
  Qed.
End Append.
