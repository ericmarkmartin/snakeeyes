From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadLocks.
From SnakeEyes.Iris Require Import Contract ThreadLocks.
From SnakeEyes.CAPI Require Import Unary Indexed Binding Status.

Definition int_flag v n := val_to_Z v i32 = Some n.
Definition lock_wait v us := val_to_Z v i64 = Some us.
Definition plain_status v r := val_to_Z v i32 = Some (lock_code r).
Definition timed_status v r := val_to_Z v u32 = Some (lock_code r).

Section Locks.
  Context `{!refinedcG Σ}.
  Variable errors : platform_errors.
  Variable share held : loc -> Qp -> iProp Σ.
  Variable protected : iProp Σ.
  Implicit Types (api : loc).

  Definition lock_pointer v (out : option loc) : iProp Σ :=
    (⌜pointer_value v out⌝ ∗ wp_if_precond (default NULL_loc out))%I.

  Definition allocate_api api :=
    allocate_spec share protected lock_pointer
      (projected_binding (λ _ : unit, Call (Val api) []) id).

  Definition free_api api := free_spec share protected
    (projected_binding (call_ptr api) (λ _, tt)).

  Definition acquire_api api := acquire_spec errors share held protected int_flag plain_status
    (projected_binding (λ arg : loc * val, call_index api arg.1 arg.2) id).

  Definition call_timed api (h : loc) (timeout flag : val) :=
    Call (Val api) [Val h; Val timeout; Val flag].

  Definition timed_api api := timed_spec errors share held protected int_flag lock_wait timed_status
    (projected_binding (λ args : loc * val * val, call_timed api args.1.1 args.1.2 args.2) id).

  Definition release_api api := release_spec share held protected
    (projected_binding (call_ptr api) (λ _, tt)).

  Lemma wp_attempt_calls acquire release h q :
    acquire_api acquire -∗ release_api release -∗ share h q -∗
    WP call_index acquire h (i2v 0 i32) {{ z, ∃ success : bool,
      ⌜val_to_Z z i32 = Some (bool_code success)⌝ ∗
      if success then WP call_ptr release h {{ _, share h q }} else share h q }}.
  Proof.
    iIntros "Hacquire Hrelease Hq".
    iPoseProof (attempt_calls errors share held protected int_flag plain_status
      (projected_binding (λ arg : loc * val, call_index acquire arg.1 arg.2) id)
      (projected_binding (call_ptr release) (λ _, tt)) h q (i2v 0 i32)
      (i2v_bool_Some false i32) with "Hacquire Hrelease Hq") as "H".
    iApply (wp_wand with "H"). iIntros (z) "H".
    iDestruct "H" as (b Hz) "H". iExists b. destruct b; iSplit; done.
  Qed.

  Lemma wp_temporary_calls alloc free :
    allocate_api alloc -∗ free_api free -∗ protected -∗
    WP Call (Val alloc) [] {{ v, ∃ out, lock_pointer v out ∗
      match out with None => protected | Some h => WP call_ptr free h {{ _, protected }} end }}.
  Proof.
    exact (allocate_free share protected lock_pointer
      (projected_binding (λ _ : unit, Call (Val alloc) []) id)
      (projected_binding (call_ptr free) (λ _, tt))).
  Qed.
End Locks.
