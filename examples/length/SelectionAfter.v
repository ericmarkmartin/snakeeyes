From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Palladium Require Import Select SelectReport.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool ReserveHeap
  SequenceCheck Increment CountWord ListResizeFrame ListSlots ListAllocated.
From SnakeEyes.Examples.Length Require Import TruthAllocated SelectionDispatch SelectionCounts.

(* The second argument is either the receiver or the repeated item
   in its original list. There are just two physical count cells.
   The receiver has already gained a self-edge by the time the
   promotion executes. *)
Definition right_operand {A} (same : bool) (x y : A) := if same then x else y.

Lemma after_false_member {A} how same (x y : A) :
  selected_identity how x (right_operand same x y) false ∈ [y;x].
Proof. by destruct same, how; rewrite elem_of_cons list_elem_of_singleton; auto. Qed.

Section Promotion.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable pool : reserve_world.
  Variable p t base item : loc.
  Variable flags k l cap : Z.
  Local Notation success := (reserve_heap o c d thread interp cls mt pool None).
  Local Notation changed := (after_capacity 2 cap).
  Local Notation array := (truth_array token o c d thread interp cls mt pool p t base item flags k cap).

  Definition promoted_array selected :=
    (⌜p.2 ≠ item.2 ∧ item.2 ≠ 0⌝ ∗ type_flags t flags ∗ upper_half p ∗
      promoted_counts p item (incremented k) l selected ∗ success ∗
      ∃ fresh, ⌜2 < cap -> fresh = base⌝ ∗
        list_header p fresh 3 changed ∗ list_slots token fresh [item;item;p] changed)%I.

  Theorem wp_promote_after_append promote selected :
    0 < k -> 0 < l -> selected ∈ [item;p] ->
    promote_code promote -∗ array None -∗ low_count item l -∗
    WP call_ptr promote selected {{ v, ⌜v = val_of_loc selected⌝ ∗ promoted_array selected }}.
  Proof.
    iIntros (Hk Hl Hmember) "Hcode (%Hitem & Hflags & Hhi & Hcount & Hpool & Hstorage) Hother".
    have Hne : p ≠ item by intros Heq; apply (proj1 Hitem); rewrite Heq.
    have Hinc : 0 < incremented k.
    { rewrite /incremented. apply Z.min_glb_lt; [lia|done]. }
    iAssert (operand_counts p item (incremented k) l) with "[Hcount Hother]" as "Hcounts".
    { rewrite /operand_counts decide_False; last done. by iFrame. }
    iPoseProof (wp_promote_operand _ _ _ _ _ _ Hinc Hl Hmember with "Hcode Hcounts") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hcounts]".
    rewrite /promoted_array. by iFrame.
  Qed.
End Promotion.
