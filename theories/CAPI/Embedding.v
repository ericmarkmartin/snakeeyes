From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Metadata Embedding.
From SnakeEyes.Iris Require Import Contract Embedding.
From SnakeEyes.CAPI Require Import Binding.

Definition no_args (api : loc) (_ : unit) := Call (Val api) [].
Definition signal_mode v (b : bool) := val_to_Z v i32 = Some (if b then 1 else 0).

Section Calls.
  Context `{!refinedcG Σ}.
  Definition default_entry api := projected_binding (no_args api) (λ _, tt).
  Definition explicit_entry (api : loc) :=
    projected_binding (λ v : val, Call (Val api) [Val v]) (λ _, tt).
  Definition finish_entry (report : bool) api : binding Σ unit bool :=
    caesium_binding (no_args api)
      (λ v failed, if report then val_to_Z v i32 = Some (status failed) else True).
  Definition read_entry api : binding Σ unit Z :=
    caesium_binding (no_args api) (λ v n, val_to_Z v i32 = Some n).

  Context {W T I F : Type}.
  Variable m : embedding W T I F.
  Variable ops : process_ops Σ W T I.

  Definition initialize_api api := start_spec m ops default_signals (default_entry api).
  Definition initialize_ex_api api := start_spec m ops signal_mode (explicit_entry api).
  Definition finalize_api report api := finish_spec m ops (finish_entry report api).

  Definition cycle_result settings w v :=
    (∃ failed, ⌜val_to_Z v i32 = Some (status failed)⌝ ∗ cycle_post m ops settings w failed)%I.

  Lemma wp_cycle_calls first again finish stale settings w :
    initialize_ex_api first -∗ initialize_api again -∗ finalize_api true finish -∗
    process m ops (Dormant stale settings) w -∗ safe_start ops false settings w -∗
    WP Call (Val first) [Val (i2v 0 i32)] {{ _, WP Call (Val again) [] {{ _,
      WP Call (Val finish) [] {{ cycle_result settings w }} }} }}.
  Proof.
    apply (run_cycle m ops signal_mode (explicit_entry first) (default_entry again)
      (finish_entry true finish) (i2v 0 i32) stale settings w eq_refl).
  Qed.

  Definition repeated_result s w v :=
    (⌜val_to_Z v i32 = Some 0⌝ ∗ repeated_post m ops s w false)%I.

  Lemma wp_repeated_calls first second s w :
    finalize_api false first -∗ finalize_api true second -∗ process m ops s w -∗
    WP Call (Val first) [] {{ _, WP Call (Val second) [] {{ repeated_result s w }} }}.
  Proof.
    iIntros "Hfirst Hsecond Hstate".
    iPoseProof (run_repeated m ops (finish_entry false first) (finish_entry true second)
      s w with "Hfirst Hsecond Hstate") as "H".
    iApply (wp_wand with "H"). iIntros (_) "H". iDestruct "H" as (hidden) "[_ H]".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (failed Hv) "[%Hok H]".
    subst failed. rewrite /repeated_result /repeated_post. by iFrame.
  Qed.
End Calls.

Section Queries.
  Context `{!refinedcG Σ} {X : Type}.
  Variable position : X -> point.
  Variable view : X -> iProp Σ.

  Definition query_api which api := query_spec position view which (read_entry api).
  Definition probe_result x v :=
    (⌜val_to_Z v i32 = Some (indicator (position x))⌝ ∗ view x)%I.

  Lemma wp_probe_calls initialized finalizing x :
    query_api IsInitialized initialized -∗ query_api IsFinalizing finalizing -∗ view x -∗
    WP Call (Val initialized) [] {{ v, ⌜val_to_Z v i32 = Some (flag IsInitialized (position x))⌝ ∗
      match position x with
      | Initialized => view x
      | _ => WP Call (Val finalizing) [] {{ probe_result x }}
      end }}.
  Proof.
    iIntros "Hi Hf Hview".
    iPoseProof (run_probe position view (read_entry initialized) (read_entry finalizing)
      x with "Hi Hf Hview") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (n Hv) "[%Heq H]".
    subst n. iSplit; first done. destruct (position x) eqn:Hpoint; try done;
      iApply (wp_wand with "H"); iIntros (r) "H"; iDestruct "H" as (u Hr) "[%Hu $]";
      subst u; iPureIntro; by rewrite Hpoint.
  Qed.
End Queries.
