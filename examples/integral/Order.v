From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace IntegerWidths
  IndexedInteger LongOrder LongObservation.
From SnakeEyes.CAPI Require Import Unary Integral LongOrder.
From SnakeEyes.Examples.Integral Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* The two wrappers have the same ABI layout on this target. *)
  Lemma wp_ordered_client order client api p x w out after :
    effect_at (Runtime.LongOrder.signed m order x) w out after ->
    fntbl_entry client (narrow_client (conversion order) api) -∗
    ordered_spec m runtime receiver order api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i64 = Some (encode_result id (-1) out).1⌝ ∗
      receiver p x ∗ runtime after (pending out) }}.
  Proof.
    iIntros (Htrace) "Hclient Hapi Hp Hw".
    iPoseProof (wp_signed_known m runtime receiver order api p x w out after Htrace
      with "Hapi Hp Hw") as "H".
    destruct order; by iApply (wp_forward_ptr with "Hclient H").
  Qed.

  Lemma wp_long_long_compatible client api p x w :
    covers_failures m x w ->
    fntbl_entry client (impl_client_as_ll api) -∗
    ordered_spec m runtime receiver ReportFirst api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ narrow_post (indexed_model m) runtime receiver AsLongLong p x w }}.
  Proof.
    iIntros (Hcover) "Hclient Hapi Hp Hw".
    iApply (wp_forward_ptr with "Hclient").
    by iApply (wp_as_long_long_narrow with "Hapi Hp Hw").
  Qed.
End Clients.

Section Observation.
  Context `{!refinedcG Σ}.
  Variable runtime : history -> option nat -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.

  (* A legitimate -1 and a failed conversion have the same result
     bytes. Error state and release history distinguish them. *)
  Theorem wp_minus_one order client api p :
    fntbl_entry client (narrow_client (conversion order) api) -∗
    ordered_spec (profile (-1) false) runtime receiver order api -∗
    receiver p source -∗ runtime [] None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i64 = Some (-1)⌝ ∗
      receiver p source ∗ runtime (observed None) None }}.
  Proof.
    exact (wp_ordered_client _ runtime receiver order client api p _ _ _ _
      (fitting_trace order (-1)%Z ltac:(vm_compute; done))).
  Qed.

  Theorem wp_overflow order n client api p :
    ~in_field true 64 n ->
    fntbl_entry client (narrow_client (conversion order) api) -∗
    ordered_spec (profile n false) runtime receiver order api -∗
    receiver p source -∗ runtime [] None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i64 = Some (-1)⌝ ∗
      receiver p source ∗ runtime (overflow_trace order) (Some overflow_id) }}.
  Proof.
    intros Hlarge. exact (wp_ordered_client _ runtime receiver order client api p _ _ _ _
      (large_trace order n Hlarge)).
  Qed.

  Theorem wp_warning order n client api p :
    fntbl_entry client (narrow_client (conversion order) api) -∗
    ordered_spec (profile n true) runtime receiver order api -∗
    receiver p source -∗ runtime [] None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i64 = Some (-1)⌝ ∗
      receiver p source ∗ runtime (observed (Some warning_id)) (Some warning_id) }}.
  Proof.
    exact (wp_ordered_client _ runtime receiver order client api p _ _ _ _
      (warning_trace order n)).
  Qed.

  Theorem wp_direct order n promote client api p :
    ~in_field true 64 n ->
    fntbl_entry client (narrow_client (conversion order) api) -∗
    ordered_spec (profile n promote) runtime receiver order api -∗
    receiver p temporary -∗ runtime [] None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i64 = Some (-1)⌝ ∗
      receiver p temporary ∗ runtime [OverflowError] (Some overflow_id) }}.
  Proof.
    intros Hlarge. exact (wp_ordered_client _ runtime receiver order client api p _ _ _ _
      (direct_trace order n promote Hlarge)).
  Qed.
End Observation.
