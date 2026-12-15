From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI NativeThreads.
From SnakeEyes.Iris Require Import Contract NativeThreads.
From SnakeEyes.CAPI Require Import Binding Memory.

Definition unsigned_long v n := val_to_Z v u64 = Some n.
Definition stack_status v code := val_to_Z v i32 = Some code.

Section Threads.
  Context {W I : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : native_threads W Native I.
  Variable state : W -> iProp Σ.
  Implicit Types (api : loc).

  Definition init_api api :=
    init_spec model worker ops state (projected_binding (λ _ : unit, Call (Val api) []) (λ _, tt)).

  Definition id_api kind api :=
    identity_spec model worker ops state unsigned_long kind
      (projected_binding (λ _ : unit, Call (Val api) []) id).

  Definition stack_api api :=
    stack_spec model worker ops state size_arg (projected_binding (λ _ : unit, Call (Val api) []) id).

  Definition set_stack_api api :=
    set_stack_spec model worker ops state size_arg stack_status
      (projected_binding (λ v : val, Call (Val api) [Val v]) id).

  Lemma wp_init_ident (init get : loc) w :
    on_worker model worker w ->
    init_api init -∗ id_api ThreadIdent get -∗ state w -∗
    WP Call (Val init) [] {{ _, WP Call (Val get) [] {{ v,
      ⌜unsigned_long v (identity ops worker ThreadIdent)⌝ ∗ initialized_post model worker ops state w }} }}.
  Proof.
    exact (initialized_identity model worker ops state unsigned_long
      (projected_binding (λ _ : unit, Call (Val init) []) (λ _, tt))
      (projected_binding (λ _ : unit, Call (Val get) []) id) ThreadIdent w).
  Qed.

  Lemma wp_configuration (set get : loc) v size t i w :
    size_arg v size -> attached_thread model worker t i w ->
    set_stack_api set -∗ stack_api get -∗ state w -∗
    WP Call (Val set) [Val v] {{ _, WP Call (Val get) [] {{
      configured model worker ops state size_arg t i w size }} }}.
  Proof.
    exact (configure_calls model worker ops state size_arg stack_status
      (projected_binding (λ v : val, Call (Val set) [Val v]) id)
      (projected_binding (λ _ : unit, Call (Val get) []) id) v size t i w).
  Qed.

  Context {O E : Type}.
  Variable info : info_model W I O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition thread_info_api api :=
    info_spec model worker info runtime pointer_value owned
      (projected_binding (λ _ : unit, Call (Val api) []) id).
End Threads.
