From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Recursion.
From SnakeEyes.Iris Require Import Contract Recursion.
From SnakeEyes.CAPI Require Import Unary CString Status Binding.

Definition limit_arg v n := val_to_Z v i32 = Some n.

(* The public function returns the result of logical && in this
   build. The failing result is 1, even though the slow path returns -1. *)
Definition enter_status {E} (out : api_result unit E) :=
  (encode_result status_code 1 out).1.

Definition repr_code entry :=
  match entry with AlreadyRendering => 1 | BeginRendering _ => 0 end%Z.

Definition repr_status {E} (out : api_result repr_entry E) :=
  (encode_result repr_code (-1) out).1.

Section Call.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : call_state W -> option E -> iProp Σ.
  Variable overflow : text -> W -> E -> W -> Prop.
  Variable guard : Z -> iProp Σ.

  Definition get_limit_api (api : loc) :=
    get_limit_spec runtime (caesium_binding (λ _, Call (Val api) []) limit_arg).

  Definition set_limit_api (api : loc) :=
    set_limit_spec runtime limit_arg (projected_binding (λ v : val, Call (Val api) [Val v]) (λ _, tt)).

  Definition enter_api (api : loc) :=
    enter_spec runtime overflow (λ h : loc * Qp, cstring_fraction h.1 h.2) guard
      (caesium_binding (λ h, call_ptr api h.1) (λ v out, val_to_Z v i32 = Some (enter_status out))).

  Definition leave_api (api : loc) :=
    leave_spec runtime guard (projected_binding (λ _, Call (Val api) []) (λ _, tt)).

  Definition guard_post p q bytes s v : iProp Σ :=
    (cstring_fraction p q bytes ∗ ∃ out after, ⌜call_guard overflow bytes s out after⌝ ∗
       ⌜val_to_Z v i32 = Some (enter_status out)⌝ ∗ runtime after (pending_error out))%I.

  Lemma guard_succeeded p q bytes s v :
    0 <= c_left s -> guard_post p q bytes s v -∗
    cstring_fraction p q bytes ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime s None.
  Proof.
    iIntros (Hroom) "[$ H]". iDestruct "H" as (out after Hstep Hv) "Hs".
    destruct (guard_with_room _ _ _ _ _ Hroom Hstep) as [-> ->]. by iFrame.
  Qed.
End Call.

Section Repr.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : repr_state W O -> option E -> iProp Σ.
  Variable ops : repr_ops W O E.
  Variable receiver : loc -> O -> iProp Σ.
  Variable guard : O -> bool -> iProp Σ.

  Definition repr_enter_api api :=
    repr_enter_spec runtime ops receiver guard (int_binding repr_code (call_ptr api)).

  Definition repr_leave_api api :=
    repr_leave_spec runtime ops receiver guard (projected_binding (call_ptr api) (λ _, tt)).

  Definition repr_guard_post p x s v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜repr_guard ops x s out after⌝ ∗
       ⌜val_to_Z v i32 = Some (repr_status out)⌝ ∗ runtime after (pending_error out))%I.

  Lemma guard_cycle p x s v :
    In x (active s) -> repr_guard_post p x s v -∗
    receiver p x ∗ ⌜val_to_Z v i32 = Some 1⌝ ∗ runtime s None.
  Proof.
    iIntros (Hin) "[$ H]". iDestruct "H" as (out after Hstep Hv) "Hs".
    destruct Hstep as (mid & H & Hafter). destruct (repr_active _ _ _ _ _ Hin H) as [-> ->].
    simpl in Hafter. subst. by iFrame.
  Qed.
End Repr.
