From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Stack Branch.
From SnakeEyes.CPython Require Import UCS4Frame UCS4Room UCS4Arithmetic IntegerCell Payload
  UnicodeAllocation UnicodeNew MemoryGC ReserveCells CFunctionClass ReferenceWrappers.

Local Open Scope Z_scope.

Definition four_byte_request (api : loc) count :=
  IfE (IntOp i32) (four_byte_overflow count)
    (UnOp (CastOp PtrOp) PtrOp (Val NULL_loc))
    (UnOp (CastOp PtrOp) PtrOp
      (Call (Val api) [four_byte_extent count])).

Definition ucs_request e f :=
  four_byte_request (uc_malloc e) (use{IntOp i64} (Val (uf_need f)))%E.

Lemma ucs_from_word p :
  has_layout_loc p void* -> has_layout_loc p (it_layout u32).
Proof.
  rewrite /has_layout_loc /aligned_to caesium_config.enforce_alignment_value.
  change ((8 | p.2) -> (4 | p.2)). intros [k ->]. exists (k * 2). ring.
Qed.

Section Request.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ucs_alloc n (p : loc) :=
    (⌜p.2 ≠ 0⌝ ∗ token MemDomain p (4 * n)%nat ∗ ucs_room p n)%I.

  Lemma ucs_from_malloc api v n :
    val_to_Z v u64 = Some (4 * Z.of_nat n) ->
    malloc_api (aligned_ticket token) MemDomain api -∗
    WP Call (Val api) [Val v] {{ unicode_space emp (ucs_alloc n) }}.
  Proof.
    iIntros (Hv) "#Hmalloc".
    iPoseProof ("Hmalloc" $! v (4 * Z.of_nat n)%Z with "[]") as "Hrun"; first done.
    iApply (wp_wand with "Hrun"). iIntros (r) "(%p & %Hr & [->|Halloc])".
    - iLeft. by iSplit.
    - iDestruct "Halloc" as (bytes [Hnz [_ [Hsize _]]]) "[(%Hp & Htoken) Hbytes]".
      destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbound".
      iDestruct (loc_in_bounds_ptr_in_range with "Hbound") as %[Hlo _].
      change (1 ≤ p.2) in Hlo. have Haddr : p.2 ≠ 0 by lia.
      change (Z.of_nat (length bytes) = 4 * Z.of_nat n) in Hsize.
      have Hlen : length bytes = (4 * n)%nat by lia.
      iRight. iExists p. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      rewrite /ucs_alloc /ucs_room -Hlen. iFrame.
      iSplit; first done. iSplit; first by iPureIntro; apply ucs_from_word.
      done.
  Qed.

  (* Evaluate the checked PyMem_New expansion. An oversized request
     returns NULL directly, without touching the allocator. *)
  Lemma wp_four_byte_request api count P n Φ :
    reads_size P count (Z.of_nat n) -∗ P -∗
    (⌜Z.of_nat n ≤ ucs_limit⌝ -∗ malloc_api (aligned_ticket token) MemDomain api) -∗
    (∀ v, P -∗ unicode_space emp (ucs_alloc n) v -∗ Φ v) -∗
    WP four_byte_request api count {{ Φ }}.
  Proof.
    iIntros "#Hread Hn Hmalloc Hnext". rewrite /four_byte_request. wp_bind.
    iApply (wp_four_byte_overflow _ _ (Z.of_nat n) _ ltac:(lia) with "Hread Hn"). iIntros "Hn".
    destruct (bool_decide (Z.of_nat n > ucs_limit)) eqn:Hlarge.
    - iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply ("Hnext" with "Hn []"). iLeft. iSplit; last done.
      iPureIntro. apply val_to_of_loc.
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply wp_operand.
      iApply wp_call_bind. iApply @wp_value. simpl.
      apply bool_decide_eq_false_1 in Hlarge.
      have Hlimit : Z.of_nat n ≤ ucs_limit by lia.
      have Hrange : 4 * Z.of_nat n ∈ u64.
      { apply ucs_limit_iff in Hlimit. change (4 * Z.of_nat n ≤ 9223372036854775807) in Hlimit.
        change (0 ≤ 4 * Z.of_nat n ≤ 18446744073709551615). lia. }
      iApply (wp_four_byte_extent _ _ _ _ Hrange with "Hread Hn"). iIntros (x Hx) "Hn".
      iPoseProof (ucs_from_malloc _ _ _ Hx with "(Hmalloc [//])") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "Hspace".
      iApply (wp_cast_space with "Hspace"). by iApply ("Hnext" with "Hn").
  Qed.

  Lemma wp_ucs_request e f n Φ :
    integer_field (uf_need f) i64 (Z.of_nat n) -∗
    (⌜Z.of_nat n ≤ ucs_limit⌝ -∗ malloc_api (aligned_ticket token) MemDomain (uc_malloc e)) -∗
    (∀ v, integer_field (uf_need f) i64 (Z.of_nat n) -∗ unicode_space emp (ucs_alloc n) v -∗ Φ v) -∗
    WP ucs_request e f {{ Φ }}.
  Proof.
    iApply (wp_four_byte_request with "[]"). iApply reads_ucs_count.
  Qed.
End Request.
