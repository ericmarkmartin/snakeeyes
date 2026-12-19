From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeWitness NativeCells NativeInspect NativeFrozen NativeSlices.

Local Open Scope Z_scope.

(* A short way to construct the premises of a loan from a concrete
   execution state. It checks both endpoints and every byte's lock
   and provenance. Reading past a preceding loan therefore fails. *)
Local Remove Hints mbyte_dec_eq : typeclass_instances.
Local Existing Instance NativeWitness.fragment_dec.

Definition check_slice h l v :
    test (heap_state_loc_in_bounds l (length v) h ∧ stack_bytes l v 0 h.(hs_heap)).
Proof.
  destruct l as [[|[i|]|] a]; [exact Rejected| |exact Rejected|exact Rejected].
  destruct (h.(hs_allocs) !! i) as [al|] eqn:Ha; last exact Rejected.
  destruct (decide (min_alloc_start ≤ al.(al_start) ∧ al_end al ≤ max_alloc_end ∧
    al.(al_start) ≤ a ∧ a + length v ≤ al_end al)) as [H|]; last exact Rejected.
  destruct (read_bytes h.(hs_heap) a (ProvAlloc (Some i)) (RSt 0) (length v))
    as [w Hw|]; last exact Rejected.
  destruct (decide (w = v)) as [Heq|]; last exact Rejected.
  refine (Accepted tt _). split.
  - exists i,al. unfold allocation_in_range. simpl. tauto.
  - subst w. exact (lookup_stack (ProvAlloc (Some i),a) v h.(hs_heap) i eq_refl (proj2 Hw)).
Defined.

Fixpoint check_slices h fields : test (heap_slices h fields).
Proof.
  destruct fields as [|[l v] rest].
  - exact (Accepted tt I).
  - destruct (check_slice h l v) as [_ H|]; last exact Rejected.
    destruct (check_slices (cut_frozen h l v) rest) as [_ Hrest|]; last exact Rejected.
    exact (Accepted tt (conj (proj1 H) (conj (proj2 H) Hrest))).
Defined.

Lemma checked_slices h fields :
  (if check_slices h fields is Accepted _ _ then True else False) ->
  heap_slices h fields.
Proof. by destruct (check_slices h fields). Qed.
