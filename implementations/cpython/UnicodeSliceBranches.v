From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Probe UCS4Widen UnicodeJoinProbe
  UnicodeSliceFrame UnicodeSliceBounds UnicodeSliceMeasure UnicodeSliceInput.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Branches.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ul_range e p i j n Φ :=
    (if ul_outside i j n then WP Call (Val (ul_empty e)) [] {{ Φ }}
     else ul_input e p i (j - i) Φ)%I.

  Definition ul_partial e p i j n Φ :=
    (if ul_negative i j then WP ul_index_error e {{ _, Φ (val_of_loc NULL_loc) }}
     else ul_range e p i j n Φ)%I.

  Definition ul_route e p i j n Φ :=
    (if ul_whole i j n then WP call_ptr (ul_same e) p {{ Φ }}
     else ul_partial e p i j n Φ)%I.

  Lemma wps_ul_span e f p i j n Φ :
    0 ≤ i ≤ j ->
    pointer_word (ul_self f) p -∗ ul_fields f i j n -∗ ul_locals f -∗
    ul_input e p i (j - i) Φ -∗ WPs Goto "#3" {{ ul_blocks e f, ul_post f Φ }}.
  Proof.
    iIntros (Hbounds) "Ha Hfields Hlocals (%P & %ascii & %width & %d & Hflag & Hkind & Hdata & HP & Hcall)".
    ul_jump. iApply (wps_ul_difference _ _ _ _ _ _ _ Hbounds with "Hfields").
    iIntros "Hfields". wps_bind.
    iPoseProof (read_uj_value _ _ (ul_self f) with "Hflag") as "#Htest".
    iApply ("Htest" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    destruct ascii.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_ul_ascii with "Hdata Ha Hfields Hlocals HP Hcall").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply (wps_ul_kind with "Hkind Hdata Ha Hfields Hlocals HP Hcall").
  Qed.

  (* Equality strictly inside the string still calls a constructor
     with size zero. Only the two outside tests skip those calls. *)
  Lemma wps_ul_range e f p i j n Φ :
    0 ≤ i ->
    pointer_word (ul_self f) p -∗ ul_fields f i j n -∗ ul_locals f -∗
    ul_range e p i j n Φ -∗ WPs Goto "#2" {{ ul_blocks e f, ul_post f Φ }}.
  Proof.
    iIntros (Hi) "Ha Hfields Hlocals Hrange". ul_jump. wps_bind.
    iApply (read_ul_outside with "Hfields"). iIntros (v Hv) "Hfields".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iEval (rewrite /ul_range) in "Hrange". destruct (ul_outside i j n) eqn:Hout.
    - ul_jump. ul_jump. wps_bind. iApply (wp_wand with "Hrange"). iIntros (r) "Hout".
      iApply wps_return. by iApply (ul_finish with "Ha Hfields Hlocals Hout").
    - ul_jump. iApply (wps_ul_span with "Ha Hfields Hlocals Hrange").
      rewrite /ul_outside in Hout. apply orb_false_iff in Hout as [_ Hj].
      apply bool_decide_eq_false_1 in Hj. lia.
  Qed.

  Lemma wps_ul_partial e f p i j n Φ :
    pointer_word (ul_self f) p -∗ ul_fields f i j n -∗ ul_locals f -∗
    ul_partial e p i j n Φ -∗ WPs Goto "#1" {{ ul_blocks e f, ul_post f Φ }}.
  Proof.
    iIntros "Ha Hfields Hlocals Hpart". ul_jump. wps_bind.
    iApply (read_ul_negative with "Hfields"). iIntros (v Hv) "Hfields".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iEval (rewrite /ul_partial) in "Hpart". destruct (ul_negative i j) eqn:Hbad.
    - ul_jump. wps_bind. rewrite /AddrOf. iApply (wp_wand with "Hpart"). iIntros (r) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return. by iApply (ul_finish with "Ha Hfields Hlocals Hout").
    - ul_jump. iApply (wps_ul_range with "Ha Hfields Hlocals Hpart").
      rewrite /ul_negative in Hbad. apply orb_false_iff in Hbad as [Hi _].
      apply bool_decide_eq_false_1 in Hi. lia.
  Qed.
End Branches.
