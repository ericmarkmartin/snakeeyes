From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck FieldValidity Probe
  ReserveCells GCHeader UnicodeClass UnicodeNewFrame UnicodeModifiable UnicodeJoinFrame
  UnicodeJoinGuard UnicodeJoinSource UnicodeJoinSources UnicodeJoinText UnicodeJoinMaximum
  UnicodeEmpty UnicodeAppendTyped UnicodeAppendPair UnicodeAppendExtend UnicodeAppendProbe
  UnicodeAppend UnicodeMoveLoan UnicodeMoveGate.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Regular.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Definition um_live p q rt t flags :=
    ((type_word p t ∗ type_flags t flags) ∗ object_type q t ∗ object_type (empty_unicode rt) t)%I.

  (* Keep full access to the left type pointer while checking both
     objects against a single copy of the flags on the same type. *)
  Lemma wp_um_typed api env rt pv p q t flags R :
    feature flags (1 ≪ 28) = true ->
    p.2 ≠ (empty_unicode rt).2 -> q.2 ≠ (empty_unicode rt).2 ->
    ua_pair_code api env rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    pointer_word pv p -∗ um_live p q rt t flags -∗
    (pointer_word pv p -∗ um_live p q rt t flags -∗ ua_regular env pv p q (λ _, R)) -∗
    WP call_pair api pv q {{ _, R }}.
  Proof.
    iIntros (Hflags Hp Hq) "#Hcode Hrt Hslot Htypes Hnext".
    iPoseProof "Hcode" as "(_ & #Htype & _)".
    iApply (wp_ua_regular _ _ _ _ _ _ _ _ Hp Hq with
      "Hcode Hrt [] [] [] Hslot Htypes Hnext").
    - iPoseProof (um_operand _ p t flags with "Htype") as "#Hop".
      iEval (rewrite Hflags) in "Hop". iDestruct "Hop" as "[#Hvalid #Hread]". iSplit.
      + iApply (valid_inside with "[] Hvalid"). by iIntros "!> [$ _]".
      + iApply (uj_check_loan with "[] Hread"). iIntros "!> [$ Hrest] HP". by iFrame.
    - iApply (ua_text_from _ _ _ t _ Hflags with "Htype").
      iIntros "!> [[Hp $] [$ Hz]] [Hq Hflags]". by iFrame.
    - iApply (valid_inside _ (object_type (empty_unicode rt) t)); last iApply ptr_field_valid.
      by iIntros "!> (_ & _ & $)".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma um_regular env m pv p new c a q y flags R :
    nu_type new = mo_base m -> ua_type env = nu_type new -> join_class c (ui_class y) = c ->
    Z.of_nat (length a + ui_count y) ≤ max_int i64 ->
    fntbl_entry (uj_length (ua_common env)) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    ua_probe_code env m -∗ um_test token p new c a q y flags -∗
    (um_test token p new c a q y flags -∗ ua_extend env pv q (length a) (ui_count y) (λ _, R)) -∗
    ua_regular env pv p q (λ _, R).
  Proof.
    iIntros (Hty Hbase Hclass Hn) "#Hlength Hprobe [[Hleft Hflags] [Htag Hright]] Hnext".
    iPoseProof (um_read_length token _ new p c a with "Hlength") as "#Hleft_len".
    iPoseProof (uj_source_length _ q y with "Hlength") as "#Hright_len".
    iDestruct (uj_pair_values with "Hleft_len Hright_len") as "[#Hx #Hy]".
    iExists (uj_plain token new p c a ∗ uj_source q y)%I, (length a), (ui_count y).
    iFrame "Hx Hy Hleft Hright". iIntros "[Hleft Hright]". rewrite decide_False; last lia.
    iAssert (⌜ui_shape y⌝)%I as %Hy. { by iDestruct "Hright" as "[$ _]". }
    iExists (um_test token p new c a q y flags), true.
    iSplitL "Hprobe"; first by iApply (um_gate _ _ _ _ _ _ _ _ _ _ Hty Hbase Hy Hclass).
    iFrame "Hnext". by iFrame.
  Qed.
End Regular.
