From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral IntegerWidths OverflowCell
  LongObservation CellObservation.
From SnakeEyes.CAPI Require Import Binary Integral OutputCell OverflowCell.
From SnakeEyes.Examples.Integral Require Import Code Output.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : history -> option nat -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Variable wide : bool.
  Local Notation body :=
    (if wide then impl_client_ll_overflow else impl_client_long_overflow).

  Theorem wp_observed_output n promote first last client api p slot :
    fntbl_entry client (body api) -∗
    monitored_at (profile n promote) runtime receiver (callbacks first last)
      api p slot source [] -∗
    receiver p source -∗ slot ↦|it_layout i32| -∗ runtime [] None -∗
    WP call_pair client p slot {{ v,
      ⌜val_to_Z v i64 = Some (overflow_pair (result n promote)).1⌝ ∗ receiver p source ∗
      stored_int i32 slot (final_value first last n promote) ∗
      runtime (final_history promote) (pending (result n promote)) }}.
  Proof.
    apply (wp_monitored_exact (profile n promote) runtime receiver (callbacks first last)
      wide client api p slot source [] (result n promote) (final_value first last n promote)
      (final_history promote)).
    intros r flag after. apply output_exact.
  Qed.

  Theorem wp_record_release n promote client api p slot :
    fntbl_entry client (body api) -∗
    monitored_at (profile n promote) runtime receiver (callbacks index_write release_write)
      api p slot source [] -∗
    receiver p source -∗ slot ↦|it_layout i32| -∗ runtime [] None -∗
    WP call_pair client p slot {{ v,
      ⌜val_to_Z v i64 = Some (overflow_pair (result n promote)).1⌝ ∗ receiver p source ∗
      stored_int i32 slot (probe n promote) ∗
      runtime (final_history promote) (pending (result n promote)) }}.
  Proof. rewrite -probe_exact. apply wp_observed_output. Qed.

  Corollary wp_minus_one_release client api p slot :
    fntbl_entry client (body api) -∗
    monitored_at (profile (-1) false) runtime receiver (callbacks index_write release_write)
      api p slot source [] -∗
    receiver p source -∗ slot ↦|it_layout i32| -∗ runtime [] None -∗
    WP call_pair client p slot {{ v, ⌜val_to_Z v i64 = Some (-1)⌝ ∗ receiver p source ∗
      stored_int i32 slot 37 ∗ runtime (final_history false) None }}.
  Proof. exact (wp_record_release (-1) false client api p slot). Qed.

  Corollary wp_large_release n client api p slot :
    ~in_field true 64 n ->
    fntbl_entry client (body api) -∗
    monitored_at (profile n false) runtime receiver (callbacks index_write release_write)
      api p slot source [] -∗
    receiver p source -∗ slot ↦|it_layout i32| -∗ runtime [] None -∗
    WP call_pair client p slot {{ v, ⌜val_to_Z v i64 = Some (-1)⌝ ∗ receiver p source ∗
      stored_int i32 slot (20 + direction n) ∗ runtime (final_history false) None }}.
  Proof.
    intros Hlarge.
    have Hvalue : (overflow_pair (result n false)).1 = -1.
    { change ((report_overflow long_max n).1 = -1).
      rewrite /report_overflow. destruct (n <? - (long_max + 1)) eqn:Hlo; first done.
      destruct (long_max <? n) eqn:Hhi; first done. exfalso. apply Hlarge.
      change (bounds CheckedSigned long_max n). apply report_fits.
      by rewrite /report_overflow Hlo Hhi. }
    have Hflag : final_value index_write release_write n false = 20 + direction n.
    { by rewrite /final_value (prepared_large n _ Hlarge). }
    rewrite -Hflag -Hvalue. exact (wp_observed_output n false index_write release_write
      client api p slot).
  Qed.

  (* The callback writes 17, but this particular integer will overwrite
     the cell before release. The ordinary client rule applies locally. *)
  Corollary wp_index_write_large n client api p slot :
    ~in_field true 64 n ->
    fntbl_entry client (body api) -∗
    monitored_at (profile n false) runtime receiver (callbacks index_write id)
      api p slot source [] -∗
    receiver p source -∗ slot ↦|it_layout i32| -∗ runtime [] None -∗
    WP call_pair client p slot {{
      overflow_post (IndexedInteger.indexed_model (profile n false)) runtime receiver
        p slot source [] }}.
  Proof.
    intros Hlarge. apply (wp_safe_client (profile n false) runtime receiver
      (callbacks index_write id) wide client api p slot source []).
    by apply rewritten_index.
  Qed.

  (* The same large integer now fails validation. No outer direction
     store occurs. The finalizer sees 17 and records 37. *)
  Corollary wp_warning_release n client api p slot :
    fntbl_entry client (body api) -∗
    monitored_at (profile n true) runtime receiver (callbacks index_write release_write)
      api p slot source [] -∗
    receiver p source -∗ slot ↦|it_layout i32| -∗ runtime [] None -∗
    WP call_pair client p slot {{ v, ⌜val_to_Z v i64 = Some (-1)⌝ ∗ receiver p source ∗
      stored_int i32 slot 37 ∗ runtime (final_history true) (Some warning_id) }}.
  Proof. exact (wp_record_release n true client api p slot). Qed.
End Clients.
