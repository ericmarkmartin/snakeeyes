From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.CAPI Require Import NativeStart NativePair NativeReturn.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge TraceBounds.

Local Open Scope nat_scope.

(* Caesium keeps a distinct allocation identity for every stack slot
   after it has been freed. These records let us count actual native
   entries independently of the addresses chosen on a particular run. *)
Definition record_count (σ : state) := size σ.(st_heap).(hs_allocs).

Lemma blocks_add_records h kind ls vs hs :
  alloc_new_blocks h kind ls vs hs ->
  size hs.(hs_allocs) = size h.(hs_allocs) + length ls.
Proof.
  induction 1 as [h k|h t hs l v ls k vs Hslot Hrest IH]; first by rewrite Nat.add_0_r.
  inversion Hslot as [? ? i ? ? a Hloc Hnew]; subst.
  rewrite IH. cbn [hs_allocs length]. rewrite map_size_insert_None; last done. by rewrite Nat.add_succ_r.
Qed.

Lemma free_keeps_records h kind slots hs :
  free_blocks h kind slots hs -> size hs.(hs_allocs) = size h.(hs_allocs).
Proof.
  induction 1 as [h k|h t hs l ly k slots Hslot Hrest IH]; first done.
  inversion Hslot as [? ? i ? ? v live dead Hloc Hentry]; subst.
  rewrite IH. cbn [hs_allocs]. apply map_size_insert_Some. by eexists.
Qed.

Lemma pair_records fn self arg σ a b hs mid τ n :
  pair_storage fn self arg σ a b hs ->
  record_count mid = record_count (entry_state σ hs) + 2 * n ->
  released (pair_frame fn a b) mid τ ->
  record_count τ = record_count σ + 2 * S n.
Proof.
  intros [_ Hslots] Hmid [Hfree _].
  apply blocks_add_records in Hslots. apply free_keeps_records in Hfree.
  unfold record_count in *. cbn [entry_state st_heap length] in Hmid,Hslots.
  rewrite Hfree Hmid Hslots. rewrite -Nat.add_assoc. f_equal. lia.
Qed.

Section Trace.
  Context {W Id : Type}.
  Variable syms : symbols.
  Local Notation V := (W * state)%type.
  Implicit Types (act : effect V Id Id) (w : W) (n : nat).

  (* For a nested chain each native call remains active until the
     next one finishes. Thus n is both a sufficient number of pairs
     for a run and the precise number of entries in any completed run. *)
  Definition nested_bound act w n out after :=
    trace_bound syms act w n out after ∧
    ∀ σ, linked syms σ -> ∀ r u τ, act (w,σ) r (u,τ) ->
      record_count τ = record_count σ + 2 * n.

  Lemma nested_local act w out after :
    (∀ σ, effect_at act (w,σ) out (after,σ)) ->
    nested_bound act w 0 out after.
  Proof.
    intros H. split; first by apply trace_local.
    intros σ _ r u τ Hr. apply H in Hr as [_ [= _ ->]]. by rewrite Nat.add_0_r.
  Qed.

  Lemma nested_redirect act next w mid n out after :
    (∀ σ r t, act (w,σ) r t <-> next (mid,σ) r t) ->
    nested_bound next mid n out after -> nested_bound act w n out after.
  Proof.
    intros H [Htrace Hcount]. split; first by eapply trace_redirect.
    intros σ Hlink r u τ. rewrite H. by apply Hcount.
  Qed.
End Trace.
