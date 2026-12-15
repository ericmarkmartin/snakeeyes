From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import SequenceCopies.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import ReserveCells MemCopyModel RepeatHelpersCode RepeatMemoryStep.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma copies_sum {A} (xs : list A) n m :
  copies (n+m) xs = (copies n xs ++ copies m xs)%list.
Proof. induction n; first done. simpl. by rewrite IHn app_assoc. Qed.

Lemma copies_chunk {A} (xs : list A) (k r : nat) :
  Z.of_nat (length (copies (Nat.min k r) xs)) =
  Z.min (Z.of_nat (length (copies k xs)))
    (Z.of_nat (length (copies (k+r) xs)) - Z.of_nat (length (copies k xs))).
Proof.
  rewrite !copies_length. destruct (Nat.le_ge_cases k r).
  - rewrite Nat.min_l; last done. rewrite Z.min_l; [done|nia].
  - rewrite Nat.min_r; last done. rewrite Z.min_r; nia.
Qed.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma wps_copy_test copy f count total Φ :
    number (mr_total f) total -∗ number (mr_copied f) count -∗
    (number (mr_total f) total -∗ number (mr_copied f) count -∗
      WPs Goto (if bool_decide (count < total) then "#2" else "#3")
        {{ memory_repeat_blocks copy f, Φ }}) -∗
    WPs Goto "#1" {{ memory_repeat_blocks copy f, Φ }}.
  Proof.
    iIntros "Hm Hc Hnext". iDestruct "Hc" as (cv [Hc Hcv]) "Hc".
    iDestruct "Hm" as (mv [Hm Hmv]) "Hm".
    memory_repeat_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hcv with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hm Hmv with "Hm"). iIntros "Hm".
    iApply (wp_int_lt _ _ _ count total); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (count < total)); iApply ("Hnext" with "[Hm] [Hc]");
      [iExists mv|iExists cv|iExists mv|iExists cv]; by iFrame.
  Qed.

  (* The initialized prefix always consists of k whole copies. The
     next memcpy adds min(k,r) more, decreasing the remaining count r,
     including when the final copy is shorter than a doubling step. *)
  Lemma wps_memory_repeat_loop copy f base (bytes old : val) n k r total Φ :
    (0 < length bytes)%nat -> total = Z.of_nat (length (copies n bytes)) ->
    total ≤ max_int i64 -> n = (k+r)%nat -> (0 < k)%nat ->
    length old = length (copies r bytes) ->
    fntbl_entry copy memcpy_body -∗ pointer_word (mr_dest f) base -∗
    number (mr_total f) total -∗ number (mr_copied f) (length (copies k bytes)) -∗
    mr_amount f ↦|it_layout i64| -∗ base ↦ (copies k bytes ++ old)%list -∗
    (pointer_word (mr_dest f) base -∗ number (mr_total f) total -∗
      number (mr_copied f) total -∗ mr_amount f ↦|it_layout i64| -∗
      base ↦ copies n bytes -∗ WPs Goto "#3" {{ memory_repeat_blocks copy f, Φ }}) -∗
    WPs Goto "#1" {{ memory_repeat_blocks copy f, Φ }}.
  Proof.
    intros Hbytes Htotal Hfit. revert k old.
    induction r as [r IH] using lt_wf_ind. intros k old Hn Hk Hlen.
    iIntros "#Hcopy Ha Hm Hc Hamount Hblock Hnext".
    iApply (wps_copy_test with "Hm Hc"). iIntros "Hm Hc".
    destruct (decide (r = 0%nat)) as [->|Hr].
    { have -> : k = n by lia.
      have -> : old = [] by apply length_zero_iff_nil.
      rewrite bool_decide_false; last lia.
      iEval (rewrite app_nil_r) in "Hblock". iEval (rewrite -Htotal) in "Hc".
      by iApply ("Hnext" with "Ha Hm Hc Hamount Hblock"). }
    have Hcount : 0 < Z.of_nat (length (copies k bytes)) < total.
    { rewrite Htotal Hn !copies_length. nia. }
    rewrite bool_decide_true; last lia.
    set j := Nat.min k r. set chunk := copies j bytes.
    have Hj : (0 < j ∧ j ≤ k ∧ j ≤ r)%nat by unfold j; lia.
    have Htake : length (take (length chunk) old) = length chunk.
    { rewrite length_take Hlen /chunk !copies_length. nia. }
    have Hdrop : length (drop (length chunk) old) = length (copies (r-j) bytes).
    { rewrite length_drop Hlen /chunk !copies_length. nia. }
    have Hamount : Z.of_nat (length chunk) =
        Z.min (Z.of_nat (length (copies k bytes))) (total - Z.of_nat (length (copies k bytes))).
    { rewrite Htotal Hn. apply copies_chunk. }
    have Hprefix : ∃ rest, copies k bytes = (chunk ++ rest)%list.
    { exists (copies (k-j) bytes). unfold chunk. rewrite -copies_sum. f_equal. lia. }
    iEval (rewrite heap_mapsto_app -{1}(take_drop (length chunk) old) heap_mapsto_app) in "Hblock".
    iDestruct "Hblock" as "(Hprefix & Hhead & Htail)".
    iApply (wps_copy_chunk copy f base _ total _ _ _ _ Hcount Hfit Hamount Htake Hprefix
      with "Hcopy Ha Hm Hc Hamount Hprefix Hhead").
    iIntros "Ha Hm Hc Hamount Hprefix Hhead".
    iApply (IH (r-j)%nat ltac:(lia) (k+j)%nat _ ltac:(lia) ltac:(lia) Hdrop
      with "Hcopy Ha Hm [Hc] Hamount [Hprefix Hhead Htail] Hnext").
    - by rewrite copies_sum length_app Nat2Z.inj_add.
    - rewrite copies_sum !heap_mapsto_app length_app Nat2Z.inj_add shift_loc_assoc.
      iEval (rewrite Htake) in "Htail". subst chunk. by iFrame.
  Qed.
End Loop.

Section Memory.
  Context `{!refinedcG Σ}.

  (* This is the extracted CPython helper. The only downstream body is
     the library memcpy model. Pointer provenance survives all copies. *)
  Theorem wp_memory_repeat api copy base dv sv (bytes old : val) n :
    (0 < n)%nat -> (0 < length bytes)%nat ->
    length old = length (copies (n-1) bytes) ->
    val_to_Z dv i64 = Some (Z.of_nat (length (copies n bytes))) ->
    val_to_Z sv i64 = Some (Z.of_nat (length bytes)) ->
    fntbl_entry api (impl__Py_memory_repeat copy) -∗ fntbl_entry copy memcpy_body -∗
    base ↦ (bytes ++ old)%list -∗
    WP Call (Val api) [Val base; Val dv; Val sv]
      {{ r, ⌜r = VOID⌝ ∗ base ↦ copies n bytes }}.
  Proof.
    iIntros (Hn Hbytes Hlen Hd Hs) "Hapi Hcopy Hbytes".
    iApply (wp_call (val_of_loc api) [val_of_loc base; dv; sv] with "Hapi").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hd).
      constructor; [exact (val_to_Z_length _ _ _ Hs)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|m ? rest ? Hm Hrest]; subst.
      inversion Hrest as [|s ? lastarg ? Hsrc Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hsize.
      destruct locals as [|c [|k [|? ?]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hm & Hs & _)". iDestruct "Hlocals" as "(Hc & Hk & _)".
      iExists (λ r, (a ↦|void*| ∗ m ↦|it_layout i64| ∗ s ↦|it_layout i64| ∗
        c ↦|it_layout i64| ∗ k ↦|it_layout i64| ∗ ⌜r = VOID⌝ ∗ base ↦ copies n bytes)%I).
      iSplitL; last first.
      { iIntros (r) "(Ha & Hm & Hs & Hc & Hk & Hpost)". simpl. by iFrame. }
      memory_repeat_jump. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hsrc Hs with "Hs"). iIntros "Hs".
      iApply (wps_store _ _ _ (IntOp i64) with "Hc"); first exact (val_to_Z_length _ _ _ Hs).
      iIntros (Hc) "Hc".
      iPoseProof (forget_int _ _ _ _ Hsrc Hs with "Hs") as "Hs".
      have Hfit := proj2 (val_to_Z_in_range _ _ _ Hd).
      iApply (wps_memory_repeat_loop copy (MemoryRepeatFrame a m s c k) base bytes old
        n 1%nat (n-1)%nat _ _ Hbytes eq_refl Hfit ltac:(lia) ltac:(lia) Hlen
        with "Hcopy [$Ha] [Hm] [Hc] Hk [Hbytes]"); first done.
      + iExists dv. by iFrame.
      + rewrite /= app_nil_r. iExists sv. by iFrame.
      + by rewrite /= app_nil_r.
      + iIntros "Ha Hm Hc Hk Hbytes". memory_repeat_jump. iApply wps_return.
        iPoseProof (forget_word with "Ha") as "Ha".
        iPoseProof (number_layout with "Hm") as "Hm".
        iPoseProof (number_layout with "Hc") as "Hc". simpl. by iFrame.
  Qed.
End Memory.
