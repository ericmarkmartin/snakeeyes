From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativeLocals NativeCapacity NativeReserve
  NativeExtension NativeWords.

(* An odd number of pointer arguments can leave the other half of
   the last pair to its callee. This matters for a chain of unary
   helpers, even if the outer stack allocator counts in pairs. *)
Definition word_space h (n : nat) :=
  ∃ a, (8 | a) ∧ min_alloc_start ≤ a ∧ a + 8 * n ≤ max_alloc_end ∧
    empty_interval h a (a + 8 * n).

Lemma capacity_words σ n m :
  (m ≤ 2*n)%nat -> capacity σ n -> word_space σ.(st_heap) m.
Proof.
  intros Hle (a & Hdiv & Hmin & Hmax & Hfree). exists a.
  split; first done. split; first done. split; first lia.
  intros p Hp. apply Hfree. lia.
Qed.

Lemma take_arguments σ fn vs n :
  fn.(f_local_vars) = [] ->
  Forall (λ ly, ly = void*) fn.(f_args).*2 ->
  Forall2 has_layout_val vs fn.(f_args).*2 ->
  word_space σ.(st_heap) (length vs + n) ->
  ∃ args locals hs, frame_storage fn vs σ args locals hs ∧ word_space hs n.
Proof.
  intros Hl Hw Hv (lo & Hdiv & Hmin & Hmax & Hfree).
  have Hempty : with_heap σ.(st_heap) no_caller = σ.(st_heap).
  { exact (f_equal st_heap (without_caller σ)). }
  pose (hi := lo + 8 * (length vs + n)%nat).
  have Hbelow : below no_caller.(hs_allocs) lo by intros i al; rewrite lookup_empty.
  have Hlen : Forall (λ v : val, length v = 8%nat) vs.
  { clear Hmax Hfree hi. revert Hv Hw. generalize (f_args fn).*2. intros lys. induction 1 as [|v ly vs lys Hfit Hrest IH]; first by constructor.
    intros [-> Htail]%Forall_cons. constructor; [exact Hfit|exact (IH Htail)]. }
  destruct (grow_words σ.(st_heap) no_caller no_caller lo hi vs (empty_separate _)
    Hbelow Hdiv Hmin ltac:(unfold hi; lia) Hmax ltac:(by rewrite Hempty) Hlen)
    as (args & h & added & Ha & Hslots & _ & _ & Hnext).
  rewrite Hempty in Ha. exists args,[],h. split.
  - split.
    + eapply word_layouts; [|exact Hslots|done].
      by rewrite (allocated_length _ _ _ _ _ Ha) (Forall2_length _ _ _ Hv).
    + split; first by rewrite Hl; constructor. exists σ.(st_heap). split; last done.
      rewrite /local_values Hl. constructor.
  - exists (lo + 8 * length vs).
    split; [destruct Hdiv as [d Hd]; exists (d + length vs); lia|].
    split; first lia. split; first lia.
    intros p Hp. apply Hnext. unfold hi. lia.
Qed.
