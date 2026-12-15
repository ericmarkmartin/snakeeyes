From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Signals.
From SnakeEyes.Iris Require Import Contract Signals.
From SnakeEyes.CAPI Require Import Binding Status.

Section Signals.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : signal_model W O E.
  Variable runtime : signal_state W -> option E -> iProp Σ.

  Definition signum v n := val_to_Z v i32 = Some n.
  Definition request_entry (api : loc) : binding Σ val Z :=
    caesium_binding (λ v : val, Call (Val api) [Val v]) signum.
  Definition request_api api := request_spec model runtime signum (request_entry api).

  Definition interrupt_entry (api : loc) : binding Σ unit unit :=
    projected_binding (λ _ : unit, Call (Val api) []) (λ _, tt).
  Definition interrupt_api api := interrupt_spec model runtime (interrupt_entry api).

  Definition occurred_entry (api : loc) : binding Σ unit bool :=
    caesium_binding (λ _ : unit, Call (Val api) [])
      (λ v b, val_to_Z v i32 = Some (bool_code b)).
  Definition occurred_api api := occurred_spec model runtime (occurred_entry api).

  Definition check_entry (api : loc) : binding Σ unit (api_result unit E) :=
    int_binding status_code (λ _ : unit, Call (Val api) []).
  Definition check_api api := check_spec model runtime (check_entry api).

  Lemma wp_invalid api v n s err :
    signum v n -> valid model n = false ->
    request_api api -∗ runtime s err -∗
    WP Call (Val api) [Val v] {{ z, ⌜val_to_Z z i32 = Some (-1)⌝ ∗ runtime s err }}.
  Proof.
    iIntros (Hv Hn) "Hapi Hs".
    iPoseProof (run_invalid model runtime signum (request_entry api) v n s err Hv Hn
      with "Hapi Hs") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (z) "H".
    iDestruct "H" as (result Hz) "[-> $]". done.
  Qed.

  Lemma wp_idle api s :
    gc_scheduled model (payload s) = false ->
    eligible model (payload s) = false \/ tripped s = false ->
    check_api api -∗ runtime s None -∗
    WP Call (Val api) [] {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime s None }}.
  Proof.
    iIntros (Hgc Hidle) "Hapi Hs".
    iPoseProof (run_idle model runtime (check_entry api) s Hgc Hidle with "Hapi Hs") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "[-> $]". done.
  Qed.

  Lemma wp_stale api s :
    gc_scheduled model (payload s) = false ->
    eligible model (payload s) = true ->
    (forall n, requested s n = false) ->
    check_api api -∗ runtime s None -∗
    WP Call (Val api) [] {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime (global s false) None }}.
  Proof.
    iIntros (Hgc Hactive Hnone) "Hapi Hs".
    iPoseProof (run_stale model runtime (check_entry api) s Hgc Hactive Hnone with "Hapi Hs")
      as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "[-> $]". done.
  Qed.

  Definition consumption s err v : iProp Σ :=
    (⌜val_to_Z v i32 = Some 1⌝ ∗ ∃ mid, ⌜interrupt model s mid ∧
      requested (consume model mid) (sigint model) = false ∧
      tripped (consume model mid) = true⌝ ∗ runtime (consume model mid) err)%I.

  Lemma wp_consume_start send take s err :
    eligible model (payload s) = true ->
    enabled (handler model (payload s) (sigint model)) = true ->
    interrupt_api send -∗ occurred_api take -∗ runtime s err -∗
    WP Call (Val send) [] {{ _, WP Call (Val take) [] {{ consumption s err }} }}.
  Proof.
    iIntros (Heligible Hon) "Hsend Htake Hs".
    iPoseProof (run_consume model runtime (interrupt_entry send) (occurred_entry take)
      s err Heligible Hon with "Hsend Htake Hs") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (_) "Htake".
    iApply (wp_wand with "Htake"). iIntros (v) "H".
    iDestruct "H" as (b Hv) "[-> $]". done.
  Qed.

  Definition delivery s v : iProp Σ :=
    (∃ out after, ⌜interrupt_check model s out after⌝ ∗
      ⌜match out with Returned _ => True | Raised _ => tripped after = true end⌝ ∗
        int_result runtime status_code out after v)%I.

  Lemma wp_delivery_start send poll s :
    interrupt_api send -∗ check_api poll -∗ runtime s None -∗
    WP Call (Val send) [] {{ _, WP Call (Val poll) [] {{ delivery s }} }}.
  Proof.
    iIntros "Hsend Hpoll Hs".
    iPoseProof (run_delivery model runtime (interrupt_entry send) (check_entry poll)
      s with "Hsend Hpoll Hs") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (_) "Hpoll".
    iApply (wp_wand with "Hpoll"). iIntros (v) "H".
    iDestruct "H" as (out Hv after Hcheck) "[Htrip Hs]".
    iExists out, after. rewrite int_result_equiv. by iFrame.
  Qed.
End Signals.
