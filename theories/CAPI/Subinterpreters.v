From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI StateLifecycle Subinterpreters.
From SnakeEyes.Iris Require Import Contract ThreadAPI Subinterpreters.
From SnakeEyes.CAPI Require Import Binding Unary ThreadAPI.

Section Binding.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Variable sub : subinterpreter_model W T I.
  Variable runtime : W -> iProp Σ.
  Variable saved : T -> I -> iProp Σ.
  Variable child_claim : I -> iProp Σ.
  Variable retired : T -> I -> iProp Σ.
  Variable handles : state_handles T I.
  Local Notation address := (thread_address handles).
  Implicit Types (f : loc).

  Definition new_api f :=
    new_spec model worker ops sub runtime saved child_claim (thread_result handles)
      (projected_binding (λ _ : unit, Call (Val f) []) id).

  Definition end_api f :=
    end_spec model worker ops sub runtime child_claim retired
      (projected_binding (λ t, call_ptr f (address t)) (λ _, tt)).

  Lemma wp_visit_calls get create finish restore t i w :
    can_visit model worker ops sub t i w ->
    thread_api model worker runtime handles get -∗ new_api create -∗ end_api finish -∗
    attach_api model worker runtime saved handles restore -∗ runtime w -∗
    WP Call (Val get) [] {{ p, ⌜thread_result handles (Some t) p⌝ ∗
      WP Call (Val create) [] {{ c, ∃ u, ⌜thread_result handles (Some u) c⌝ ∗
        WP call_ptr finish (address u) {{ _, WP call_ptr restore (address t) {{ _,
          WP Call (Val get) [] {{ v, ⌜thread_result handles (Some t) v⌝ ∗
            visit_post model worker ops sub runtime retired t i w }} }} }} }} }}.
  Proof.
    exact (visit_calls model worker ops sub runtime saved child_claim retired (thread_result handles)
      (projected_binding (λ _ : unit, Call (Val get) []) id)
      (projected_binding (λ _ : unit, Call (Val create) []) id)
      (projected_binding (λ t, call_ptr finish (address t)) (λ _, tt))
      (projected_binding (λ t, call_ptr restore (address t)) (λ _, tt)) t i w).
  Qed.
End Binding.
