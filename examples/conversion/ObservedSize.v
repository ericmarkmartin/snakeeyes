From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects IntegerWidths Conversion LongObservation
  NumberSize NumberObservation.
From SnakeEyes.CAPI Require Import Binary Reference Conversion NumberSize.
From SnakeEyes.Examples.Conversion Require Import Code NumberSize.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : history -> option nat -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Local Notation service n promote choice :=
    (number_spec (profile n promote) (policy choice) runtime receiver allowed).
  Local Notation class_arg := (live_argument receiver).

  Theorem wp_observed_size n promote choice client api p q :
    fntbl_entry client (impl_client_number_ssize api) -∗ service n promote choice api -∗
    receiver p source -∗ class_arg q (argument choice) -∗ runtime [] None -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v ssize_t = Some (encode_result id (-1) (result n promote choice)).1⌝ ∗
      receiver p source ∗ class_arg q (argument choice) ∗
      runtime (final_history n promote choice) (pending (result n promote choice)) }}.
  Proof.
    apply (wp_number_exact (profile n promote) (policy choice) runtime receiver allowed
      client api p q source (argument choice) [] (result n promote choice)
      (final_history n promote choice)); first by destruct choice. apply size_exact.
  Qed.

  Corollary wp_observed_clip n client api p :
    ~in_field true 64 n ->
    fntbl_entry client (impl_client_number_ssize api) -∗ service n false Clip api -∗
    receiver p source -∗ runtime [] None -∗
    WP call_pair client p NULL_loc {{ v,
      ⌜val_to_Z v ssize_t = Some (clip_index long_max n)⌝ ∗ receiver p source ∗
      runtime (after_clear ++ [Drop temporary None]) None }}.
  Proof.
    intros Hlarge. apply (wp_clipped (profile n false) (policy Clip) runtime receiver
      allowed client api p source temporary n [] validated after_clear).
    - apply validated_index.
    - by apply read_large.
    - by intros last.
  Qed.

  Corollary wp_replacement_result n choice client api p q :
    ~in_field true 64 n -> argument choice = Some error_class ->
    fntbl_entry client (impl_client_number_ssize api) -∗ service n false choice api -∗
    receiver p source -∗ class_arg q (argument choice) -∗ runtime [] None -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗ receiver p source ∗ class_arg q (argument choice) ∗
      runtime (after_clear ++ [Drop temporary (Some (replacement choice))])
        (Some (replacement choice)) }}.
  Proof.
    intros Hlarge Hclass. rewrite Hclass. apply (wp_replaced (profile n false) (policy choice)
      runtime receiver allowed client api p q source error_class temporary n []
      validated after_clear (replacement choice) after_clear).
    - done.
    - apply validated_index.
    - by apply read_large.
    - intros out final. split; first by intros (e & -> & -> & ->).
      intros [-> ->]. by exists (replacement choice).
    - by intros last.
  Qed.

  Corollary wp_warning n choice client api p q :
    fntbl_entry client (impl_client_number_ssize api) -∗ service n true choice api -∗
    receiver p source -∗ class_arg q (argument choice) -∗ runtime [] None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗ receiver p source ∗
      class_arg q (argument choice) ∗ runtime (observed (Some warning_id)) (Some warning_id) }}.
  Proof. exact (wp_observed_size n true choice client api p q). Qed.

  Corollary wp_ordinary_when_fitting n choice client api p q :
    in_field true 64 n ->
    fntbl_entry client (impl_client_number_ssize api) -∗ service n false choice api -∗
    receiver p source -∗ class_arg q (argument choice) -∗ runtime [] None -∗
    WP call_pair client p q {{
      index_size_post (original n choice) runtime receiver p q source (argument choice) [] }}.
  Proof.
    intros Hfit. apply (wp_compatible (profile n false) (policy choice) runtime receiver
      (original n choice) client api p q source (argument choice) []).
    - by destruct choice.
    - by intros out after.
    - by apply projection_at.
  Qed.
End Clients.
