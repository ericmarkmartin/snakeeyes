From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI StateLifecycle.
From SnakeEyes.Iris Require Import Contract StateLifecycle.
From SnakeEyes.CAPI Require Import Unary Binding Status ThreadAPI.

Section Lifecycle.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Variable runtime : W -> iProp Σ.
  Variable saved reset : T -> I -> iProp Σ.
  Variable retired : T -> iProp Σ.
  Variable authority : I -> interpreter_phase -> iProp Σ.
  Variable handles : state_handles T I.
  Local Notation address := (thread_address handles).
  Local Notation interp := (interpreter_address handles).
  Implicit Types (api : loc) (i : I) (t current : T).

  (* A null allocation result is testable without any error indicator. *)
  Definition new_pointer (out : option T) v : iProp Σ :=
    let p := default NULL_loc (address <$> out) in
    (⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p)%I.

  Definition new_thread_api api :=
    new_thread_spec model worker ops runtime saved new_pointer
      (projected_binding (λ i, call_ptr api (interp i)) id).

  Definition clear_thread_api api :=
    clear_thread_spec model worker ops runtime saved reset
      (projected_binding (λ t, call_ptr api (address t)) (λ _, tt)).

  Definition delete_thread_api api :=
    delete_thread_spec model worker ops runtime reset retired
      (projected_binding (λ t, call_ptr api (address t)) (λ _, tt)).

  Definition new_interpreter_api api :=
    new_interpreter_spec model worker ops runtime authority
      (λ i v, pointer_value v (Some (interp i)))
      (projected_binding (λ _ : unit, Call (Val api) []) id).

  Definition clear_interpreter_api api :=
    clear_interpreter_spec model worker ops runtime authority
      (projected_binding (λ i, call_ptr api (interp i)) (λ _, tt)).

  Definition delete_interpreter_api api :=
    delete_interpreter_spec model worker ops runtime authority
      (projected_binding (λ i, call_ptr api (interp i)) (λ _, tt)).

  Definition temporary_status current i w v : iProp Σ :=
    (∃ created, ⌜val_to_Z v i32 = Some (bool_code created)⌝ ∗
      temporary_post model worker ops runtime retired current i w created)%I.

  Lemma wp_temporary_calls create clear delete current i w :
    active model worker ops current i w ->
    new_thread_api create -∗ clear_thread_api clear -∗ delete_thread_api delete -∗ runtime w -∗
    WP call_ptr create (interp i) {{ p, ∃ out, new_pointer out p ∗
      match out with
      | None => temporary_post model worker ops runtime retired current i w false
      | Some t => WP call_ptr clear (address t) {{ _, WP call_ptr delete (address t) {{ _,
          temporary_post model worker ops runtime retired current i w true }} }}
      end }}.
  Proof.
    exact (temporary_calls model worker ops runtime saved reset retired new_pointer
      (projected_binding (λ i, call_ptr create (interp i)) id)
      (projected_binding (λ t, call_ptr clear (address t)) (λ _, tt))
      (projected_binding (λ t, call_ptr delete (address t)) (λ _, tt)) current i w).
  Qed.

  Lemma temporary_active current i w v :
    temporary_status current i w v -∗
    ∃ created after, ⌜val_to_Z v i32 = Some (bool_code created)⌝ ∗
      ⌜active model worker ops current i after⌝ ∗ runtime after ∗
      if created then ∃ t, retired t else True.
  Proof.
    iIntros "H". iDestruct "H" as (created Hv) "H".
    iDestruct "H" as (after Hstep) "[Hw Hgone]".
    have Hactive := proj1 (temporary_result _ _ _ _ _ _ _ _ Hstep).
    iExists created, after. iFrame "Hw". iSplit; first done. iSplit; first done.
    destruct created; last done. iDestruct "Hgone" as (t) "[_ Ht]". by iExists t.
  Qed.
End Lifecycle.
