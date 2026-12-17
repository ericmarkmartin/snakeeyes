From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeAdequacy.

Lemma execution_valid (a b : language.cfg c_lang) :
  rtc language.erased_step a b ->
  heap_state_invariant a.2.(st_heap) -> heap_state_invariant b.2.(st_heap).
Proof.
  induction 1 as [|x y z [κ Hstep] _ IH]; first done.
  intros Hinv. apply IH. destruct Hstep as [e σ q τ forks left right -> -> H].
  destruct H as [K e' q' _ _ H]. by eapply runtime_step_preserves_invariant.
Qed.

Lemma adequate_valid e σ φ :
  heap_state_invariant σ.(st_heap) ->
  adequate (Λ:=c_lang) NotStuck e σ φ ->
  adequate (Λ:=c_lang) NotStuck e σ (λ v τ, heap_state_invariant τ.(st_heap) ∧ φ v τ).
Proof.
  intros Hinv [Hpost Hsafe]. constructor; last done. intros rest τ v Hrun.
  split; [exact (execution_valid _ _ Hrun Hinv)|by eapply Hpost].
Qed.

(* An observed byte identifies its allocation in the actual heap.
   Neither a bare object identity nor mere non-nullness supplies this. *)
Lemma readable_pointer σ l v :
  heap_state_invariant σ.(st_heap) -> bytes_at l v σ -> v ≠ [] -> valid_ptr l σ.(st_heap).
Proof.
  intros (Hcell & Halive & Hrange & _) Hbytes Hne.
  destruct v as [|b v]; first done.
  destruct Hbytes as [(i & lk & Hread & Hi & _) _].
  destruct (Hcell _ _ Hread) as (al & Ha & Hp).
  change (al_start al ≤ l.2 < al_end al) in Hp.
  split.
  - exists i. split; first done. exact (Halive _ _ Hread).
  - exists i,al. split; first done. split; first done. split; first by eapply Hrange.
    split; lia.
Qed.
