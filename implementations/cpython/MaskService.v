From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeInitialize NativeSpace
  NativeClosed NativeTemporary NativeReserve.
From SnakeEyes.CPython Require Import VectorCountCode VectorServices DispatchStorage MaskArithmetic.

(* A configuration may link the C mask helper or supply the original
   service. A non-null vector slot bypasses both. *)
Definition mask_link c (σ : state) :=
  σ.(st_fntbl) !! mask_at c = None ∨
  σ.(st_fntbl) !! mask_at c = Some impl__PyVectorcall_NARGS.

Definition mask_run c σ (slot : option addr) before current :=
  match slot with
  | Some _ => current = before
  | None =>
      match σ.(st_fntbl) !! mask_at c with
      | None => current = before
      | Some _ => native_path (invoke_c (mask_at c) [i2v 0 u64])
          (entry_state σ before) (i2v 0 i64) (entry_state σ current)
      end
  end.

(* The reservation uses pairs of words. Reuse the same scratch
   space at deeper levels, paying the extra pair just once. *)
Definition mask_space c (σ : state) : nat :=
  if σ.(st_fntbl) !! mask_at c is Some _ then 1 else 0.

Lemma unused_before a v f g h p :
  heap_update a v f g h !! p = None -> h !! p = None.
Proof.
  destruct (decide (a ≤ p < a + length v)) as [Hp|Hp].
  - rewrite heap_update_lookup_in_range //; discriminate.
  - by rewrite heap_update_lookup_not_in_range; last lia.
Qed.

Lemma prepare_mask base future c σ d slot h k :
  mask_link c σ ->
  reserve base future (entry_state σ (dispatcher_heap d slot h)) (mask_space c σ + k) ->
  ∃ current, mask_run c σ slot (function_saved d slot h) current ∧
    reserve base future (entry_state σ (callback_heap d slot current)) (mask_space c σ + k).
Proof.
  intros Hlink Hspace. destruct slot as [a|].
  - exists (function_saved d (Some a) h). done.
  - unfold mask_space in Hspace. unfold mask_run, mask_space. destruct Hlink as [H|H].
    + exists (function_saved d None h). split; last done. by rewrite H.
    + rewrite H in Hspace. rewrite H.
      pose (first := function_saved d None h).
      destruct (reserve_temporary base future (entry_state σ (count_saved d first)) k Hspace)
        as (i & b & Hroom & Hrest).
      exists (retired_word first i b). split; last exact Hrest.
      refine (zero_mask_path _ (entry_state σ first) i b H _).
      destruct Hroom as (Hfresh & Halign & Hrange & Hfree).
      split; first done. split; first done. split; first done.
      intros p Hp. specialize (Hfree p Hp). by apply unused_before, unused_before in Hfree.
Qed.
