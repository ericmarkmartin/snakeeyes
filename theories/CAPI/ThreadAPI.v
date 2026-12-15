From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI.
From SnakeEyes.Iris Require Import Contract ThreadAPI.
From SnakeEyes.CAPI Require Import Unary Binding.

(* Address reuse is permitted. The logical identity and its permissions
   determine when the address is usable. *)
Record state_handles (T I : Type) := StateHandles {
  thread_address : T -> loc;
  interpreter_address : I -> loc;
  thread_nonzero : ∀ t, (thread_address t).2 <> 0;
  interpreter_nonzero : ∀ i, (interpreter_address i).2 <> 0
}.
Arguments StateHandles {T I} _ _ _ _.
Arguments thread_address {T I} _ _.
Arguments interpreter_address {T I} _ _.
Arguments thread_nonzero {T I} _ _.
Arguments interpreter_nonzero {T I} _ _.

Section Binding.
  Context {W I : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable runtime : W -> iProp Σ.
  Variable saved : T -> I -> iProp Σ.
  Variable handles : state_handles T I.
  Local Notation address := (thread_address handles).
  Local Notation interp := (interpreter_address handles).
  Implicit Types (f : loc) (t : T) (i : I).

  Definition thread_result (state : option T) v := pointer_value v (address <$> state).

  Lemma thread_result_eq t v :
    thread_result (Some t) v -> v = val_of_loc (address t).
  Proof.
    intros [Hv Hnz]. destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; first done.
    by rewrite Hnull in Hnz.
  Qed.

  Definition init_threads_api f : iProp Σ :=
    init_threads_spec runtime (projected_binding (λ _ : unit, Call (Val f) []) (λ _, tt)).

  Definition thread_api f : iProp Σ :=
    current_spec model worker runtime (λ t _, thread_result (Some t))
      (projected_binding (λ _ : unit, Call (Val f) []) id).

  Definition interpreter_api f : iProp Σ :=
    current_spec model worker runtime (λ _ i v, pointer_value v (Some (interp i)))
      (projected_binding (λ _ : unit, Call (Val f) []) id).

  Definition thread_owner_api f : iProp Σ :=
    known_state_spec model worker runtime (λ t _, t)
      (λ _ i v, pointer_value v (Some (interp i)))
      (projected_binding (λ t, call_ptr f (address t)) id).

  Definition thread_id_api f : iProp Σ :=
    known_state_spec model worker runtime (λ t _, t)
      (λ t _ v, val_to_Z v u64 = Some (state_number model t))
      (projected_binding (λ t, call_ptr f (address t)) id).

  (* The known interpreter is non-null and has an assigned ID. *)
  Definition interpreter_id_api f : iProp Σ :=
    known_state_spec model worker runtime (λ _ i, i)
      (λ _ i v, val_to_Z v i64 = Some (interpreter_number model i))
      (projected_binding (λ i, call_ptr f (interp i)) id).

  Definition save_api f : iProp Σ :=
    save_spec model worker runtime saved thread_result
      (projected_binding (λ _ : unit, Call (Val f) []) id).

  Definition release_thread_api f : iProp Σ :=
    release_thread_spec model worker runtime saved
      (projected_binding (λ t, call_ptr f (address t)) (λ _, tt)).

  (* PyEval_AcquireThread and PyEval_RestoreThread share this contract. *)
  Definition attach_api f : iProp Σ :=
    attach_spec model worker runtime saved
      (projected_binding (λ t, call_ptr f (address t)) (λ _, tt)).

  Definition swap_api f : iProp Σ :=
    swap_spec model worker runtime saved thread_result
      (projected_binding (λ next, call_ptr f (default NULL_loc (address <$> next))) id).

  Lemma allow_calls save restore query t i w :
    attached_thread model worker t i w ->
    save_api save -∗ attach_api restore -∗ thread_api query -∗ runtime w -∗
    WP Call (Val save) [] {{ p, ⌜thread_result (Some t) p⌝ ∗
      WP call_ptr restore (address t) {{ _, WP Call (Val query) [] {{ v,
        ⌜thread_result (Some t) v⌝ ∗ round_post model worker runtime t i w }} }} }}.
  Proof.
    exact (allow_threads model worker runtime saved thread_result
      (projected_binding (λ _ : unit, Call (Val save) []) id)
      (projected_binding (λ t, call_ptr restore (address t)) (λ _, tt))
      (projected_binding (λ _ : unit, Call (Val query) []) id) t i w).
  Qed.

  Lemma current_id_calls get read t i w :
    attached_thread model worker t i w ->
    thread_api get -∗ thread_id_api read -∗ runtime w -∗
    WP Call (Val get) [] {{ p, ⌜thread_result (Some t) p⌝ ∗
      WP call_ptr read (address t) {{ v, ⌜val_to_Z v u64 = Some (state_number model t)⌝ ∗ runtime w }} }}.
  Proof.
    exact (read_current model worker runtime thread_result
      (projected_binding (λ _ : unit, Call (Val get) []) id)
      (projected_binding (λ t, call_ptr read (address t)) id)
      (λ t _ v, val_to_Z v u64 = Some (state_number model t)) t i w).
  Qed.
End Binding.
