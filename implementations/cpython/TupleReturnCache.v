From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack PointerArray.
From SnakeEyes.CPython Require Import Fields SizeDispatch Payload TruthDispatch TypeChecks Increment
  GCTrackFrame GCReference GCLinkFields ReserveCells ListFreelist TupleArrayFrame TupleSlots
  TuplePoolFields TuplePushFrame TuplePushCheck TuplePushWrite TuplePushIndex TuplePoolPush
  TupleFreeCode TupleFreeFrame TupleFreeStorage.

Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ}.

  Definition tuple_bucket_cells interp n k first :=
    (pointer_word (tuple_head interp (n-1)) first ∗ signed_cell (tuple_count interp (n-1)) k)%I.

  (* Popping a tuple writes only the count, links and slots. Keep the
     type and size read shares that came with the private builder. *)
  Definition cached_tuple_block p cls n next :=
    (loc_in_bounds p (ly_size struct_tupleobject) ∗ count_space p ∗
      object_type p cls ∗ var_size p n ∗ gc_fresh p ∗
      pointer_word (tuple_start p) next ∗
      inline_space ((tuple_start p) offset{void*}ₗ 1) (Z.to_nat (n-1)))%I.

  Lemma valid_count_word p n : ⊢ valid_pointer (low_count p n) p.
  Proof.
    iIntros "!> (#Hb & _ & %v & %q & %Hraw & Hcell)". destruct Hraw as [Hv _].
    iSplit; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iApply (alloc_alive_loc_mono (low_word p)); first done.
    iApply (heap_mapsto_alive with "Hcell"). by rewrite (val_to_Z_length _ _ _ Hv).
  Qed.

  Lemma forget_inline p xs :
    pointer_array p 1 xs -∗ inline_space p (length xs).
  Proof.
    revert p. induction xs as [|x xs IH]; intros p; first by iIntros "_".
    iIntros "(%Hp & Hx & Hxs)". iSplitL "Hx".
    - by iApply (forget_pointer with "Hx").
    - by iApply IH.
  Qed.

  Lemma exact_push_allowed push n k :
    1 ≤ n ≤ 20 -> 0 ≤ k < 2000 ->
    push_allowed push (n-1) k (push_base push) = true.
  Proof.
    intros Hn Hk. rewrite /push_allowed /same_type !andb_true_iff.
    repeat split; apply bool_decide_eq_true; lia.
  Qed.

  (* Discharging this continuation after the last element release is
     essential. Earlier callbacks could have filled the bucket. *)
  Theorem dispose_to_cache e push p t interp n k next xs Q :
    1 ≤ n ≤ 20 -> 0 ≤ k < 2000 -> Z.of_nat (length xs) = n ->
    push_entries push (td_push e) -∗ freelist_context (push_tls push) t interp -∗
    low_count (push_base push) (max_int u32) -∗ tuple_bucket_cells interp n k next -∗
    loc_in_bounds p (ly_size struct_tupleobject) -∗ count_space p -∗ gc_fresh p -∗
    object_type p (push_base push) -∗ var_size p n -∗ pointer_array (tuple_start p) 1 xs -∗
    (freelist_context (push_tls push) t interp -∗ low_count (push_base push) (max_int u32) -∗
      tuple_bucket_cells interp n (k+1) p -∗ cached_tuple_block p (push_base push) n next -∗ Q) -∗
    dispose_tuple e p Q.
  Proof.
    iIntros (Hn Hk Hlen) "#Hpush Hctx Hcls [Hhead Hk] #Hp Hspace Hfresh Htype Hsize Hxs Hnext".
    destruct xs as [|x xs]; first by cbn in Hlen; lia.
    cbn [length] in Hlen.
    iDestruct "Hxs" as "(%Hx & Hx & Hxs)".
    iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
    iPoseProof (forget_inline with "Hxs") as "Hxs".
    replace (length xs) with (Z.to_nat (n-1)) by lia.
    iPoseProof (valid_count_word (push_base push) (max_int u32)) as "#Hvalid".
    iApply (wp_maybe_freelist_push _ _ _ _ _ _ n k with
      "Hpush Hvalid Hvalid Hctx Hsize Htype Hcls"); first lia.
    rewrite /push_request decide_False; last lia.
    rewrite /push_counter decide_True; last lia.
    rewrite /push_action (exact_push_allowed _ _ _ Hn Hk).
    iFrame "Hk". iExists next. iSplitL "Hhead Hx"; first by iFrame.
    iIntros "(Hhead & Hk & Hlink) Hctx Hsize [Htype Hcls]".
    iExists 1. iSplit; first done.
    iApply ("Hnext" with "Hctx Hcls [$Hhead $Hk] [Hspace Htype Hsize Hfresh Hlink Hxs]").
    by iFrame.
  Qed.
End Cache.
