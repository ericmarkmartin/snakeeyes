From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch Indexed Memory.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ObjectNewBody
  UnicodeAllocation UnicodeNew BytesNewCopy ByteArrayNewFrame ByteArrayNewFinish
  ByteArrayNewCopy ByteArrayNewRow ByteArrayNewGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Constructor.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ) (q : Qp) (data : option (list byte)).

  Definition array_header_post e n data Φ (p : loc) :=
    (if decide (p = NULL_loc) then Φ (val_of_loc NULL_loc)
     else array_paths token e p n data Φ)%I.

  Definition array_header_request e n data Φ :=
    (WP call_ptr (an_new e) (an_type e) {{ object_new_post (array_header_post e n data Φ) }})%I.

  Definition array_constructor e api data :=
    (fntbl_entry api (array_new_body e) ∗ array_set_size e ∗
      array_copy_entry e data ∗ malloc_api token MemDomain (an_malloc e))%I.

  Theorem wp_array_constructor e api src q v n data Φ :
    val_to_Z v i64 = Some (Z.of_nat n) -> array_constructor e api data -∗
    bytes_argument src q n data -∗
    (if bool_decide (Z.of_nat n = max_int i64) then
       WP Call (Val (an_oom e)) [] {{ Φ }}
     else array_header_request e n data Φ) -∗
    WP call_index api src v {{ array_out src q n data Φ }}.
  Proof.
    iIntros (Hv) "(Hfn & Hset & Hcopy & Hmalloc) Harg Hrequest".
    iApply (wp_array_new_guard _ _ _ _ _ _ Hv with "Hfn").
    have Hpos : bool_decide (Z.of_nat n < 0) = false by apply bool_decide_false; lia.
    rewrite Hpos. destruct (bool_decide (Z.of_nat n = max_int i64)) eqn:Hlimit_test.
    { iApply (wp_wand with "Hrequest"). iIntros (v') "Hpost". by iFrame. }
    have Hlimit : Z.of_nat n < max_int i64.
    { have Hfit := val_to_Z_in_range _ _ _ Hv. destruct Hfit.
      apply bool_decide_eq_false in Hlimit_test. lia. }
    iIntros (a b c d) "Ha Hb Hc Hd". array_new_jump. wps_bind. iApply wp_operand.
    iApply (wp_wand with "Hrequest"). iIntros (r) "(%p & %Hr & Hpost)".
    iAssert (unicode_space (Φ (val_of_loc NULL_loc)) (λ p, array_paths token e p n data Φ) r)
      with "[Hpost]" as "Hspace".
    { rewrite /array_header_post. destruct (decide (p = NULL_loc)) as [->|Hp].
      - iLeft. by iFrame.
      - destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
        iRight. iExists p. iSplit; first done.
        iDestruct "Hpost" as "[#Hbound Hrest]".
        iSplitR; last by iFrame "Hbound Hrest".
        iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iApply (wp_cast_space with "Hspace"). iIntros "Hspace".
    iApply (wps_unicode_space with "Hd Hspace"). iSplit.
    - iIntros "Hd Hfail". array_new_jump. iApply wps_return.
      iPoseProof (forget_word with "Ha") as "Ha".
      iPoseProof (forget_integer with "Hb") as "Hb". by iFrame.
    - iIntros (p' [Hnz Hd]) "Hd Hpaths". array_new_jump.
      iApply (wps_array_row with "Hset Hcopy Hmalloc Ha Hb Hc [$Hd] Harg Hpaths"); done.
  Qed.
End Constructor.
