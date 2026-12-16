From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral IntegerWidths IndexedInteger LongOrder.
From SnakeEyes.Iris Require Import Contract UnaryRefinement.
From SnakeEyes.CAPI Require Import Unary Scalar Integral LongOrder.

Section Profile.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation numbers := (indexed_model m).

  Definition ordinary op := narrow numbers (policy op) (max_int (target_type op)).

  (* Select the concrete schedule at the operation boundary. In
     particular, equal target_type and policy do not suffice to select
     when a temporary __index__ result is released. *)
  Definition extraction_effect op : O -> effect W Z E :=
    match op with
    | AsLong => Runtime.LongOrder.signed m ReleaseFirst
    | AsLongLong => Runtime.LongOrder.signed m ReportFirst
    | _ => ordinary op
    end.

  Definition extraction_spec op api :=
    unary_spec runtime receiver (extraction_effect op) (narrow_entry op api).

  Definition extraction_post op p x w v :=
    (receiver p x ∗ scalar_post runtime (target_type op) id (sentinel op)
      (extraction_effect op x w) v)%I.

  Lemma extraction_equiv op api :
    extraction_spec op api ⊣⊢
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
       WP call_ptr api p {{ extraction_post op p x w }})%I.
  Proof.
    symmetry. exact (scalar_unary_equiv runtime (target_type op) id
      (sentinel op) receiver (extraction_effect op) api).
  Qed.

  Lemma signed_equiv order api :
    extraction_spec (conversion order) api ⊣⊢ ordered_spec m runtime receiver order api.
  Proof. by destruct order. Qed.

  Local Lemma wide op : Decision (op = AsLongLong).
  Proof. unfold Decision. decide equality. Qed.

  Lemma ordinary_action op x w out after :
    op ≠ AsLongLong ->
    extraction_effect op x w out after <-> ordinary op x w out after.
  Proof.
    intros Hother. destruct op; try contradiction; try done.
    exact (signed_long m x w out after).
  Qed.

  Lemma ordinary_equiv op api :
    op ≠ AsLongLong ->
    extraction_spec op api ⊣⊢ narrow_spec numbers runtime receiver op api.
  Proof.
    intros Hother. rewrite narrow_spec_equiv.
    exact (unary_equivalent runtime receiver (extraction_effect op) (ordinary op)
      (narrow_entry op api) (λ x w out after, ordinary_action op x w out after Hother)).
  Qed.

  Theorem extraction_compatible op api :
    (op = AsLongLong -> forall x w, covers_failures m x w) ->
    extraction_spec op api -∗ narrow_spec numbers runtime receiver op api.
  Proof.
    intros Hcover. destruct (wide op) as [->|Hother].
    - exact (as_long_long_refines m runtime receiver api (Hcover eq_refl)).
    - rewrite (ordinary_equiv op api Hother). iIntros "$".
  Qed.

  Lemma wp_extraction_compatible op api p x w :
    (op = AsLongLong -> covers_failures m x w) ->
    extraction_spec op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ narrow_post numbers runtime receiver op p x w }}.
  Proof.
    intros Hcover. destruct (wide op) as [->|Hother].
    - exact (wp_as_long_long_narrow m runtime receiver api p x w (Hcover eq_refl)).
    - rewrite (ordinary_equiv op api Hother).
      iIntros "#Hapi Hp Hw". by iApply ("Hapi" with "Hp Hw").
  Qed.

  (* No commuting argument is needed for direct integers, including
     overflow, since the conversion never acquires an index result. *)
  Corollary wp_payload_compatible op api p x w n :
    integer_payload numbers w x = Some n ->
    extraction_spec op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ narrow_post numbers runtime receiver op p x w }}.
  Proof.
    intros Hpayload. apply wp_extraction_compatible. intros _ Hnone.
    change (integer_payload numbers w x = None) in Hnone. congruence.
  Qed.
End Profile.
