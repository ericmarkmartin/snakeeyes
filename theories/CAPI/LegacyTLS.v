From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadLocal LegacyTLS.
From SnakeEyes.Iris Require Import Contract ThreadLocal LegacyTLS.
From SnakeEyes.CAPI Require Import Binding ThreadLocal Status.

(* A logical key includes its allocation identity. Two successive
   allocations are allowed to share their nonnegative integer value. *)
Record legacy_handles (K : Type) := LegacyHandles {
  key_number : K -> Z;
  key_value : K -> val;
  key_nonnegative : forall k, 0 <= key_number k;
  key_decodes : forall k, val_to_Z (key_value k) i32 = Some (key_number k)
}.
Arguments key_number {K} _ _.
Arguments key_value {K} _ _.
Arguments key_nonnegative {K} _ _.
Arguments key_decodes {K} _ _.

Section Legacy.
  Context {K : Type} `{Countable Native, !refinedcG Σ}.
  Variable platform : legacy_platform.
  Variable policy : clear_policy.
  Variable handles : legacy_handles K.
  Variable key : K -> Qp -> key_phase -> iProp Σ.
  Variable freed : K -> iProp Σ.
  Variable running : worker_id Native -> iProp Σ.
  Variable cell : K -> nat -> worker_id Native -> loc -> iProp Σ.
  Variable worker : worker_id Native.
  Implicit Types (api : loc) (k : K) (out : option K).

  Definition legacy_assigned v out :=
    match out with Some k => v = key_value handles k | None => val_to_Z v i32 = Some (-1) end.

  Lemma assigned_decodes v out :
    legacy_assigned v out -> val_to_Z v i32 = Some (legacy_number (key_number handles) out).
  Proof. destruct out as [k|]; last done. intros ->. apply key_decodes. Qed.

  Definition key_call api k := Call (Val api) [Val (key_value handles k)].

  Definition tls_create_api api := legacy_create_spec platform key cell NULL_loc legacy_assigned
    (projected_binding (λ _ : unit, Call (Val api) []) id).

  Definition tls_delete_api api := legacy_delete_spec key freed
    (projected_binding (key_call api) (λ _, tt)).

  Definition tls_get_api api := local_get_spec key running cell local_value worker
    (projected_binding (key_call api) id).

  Definition tls_set_api api := local_set_spec key running cell local_status worker
    (projected_binding (λ arg : K * loc, Call (Val api) [Val (key_value handles arg.1); Val arg.2]) id).

  Definition tls_clear_api api := legacy_clear_spec policy key running cell NULL_loc worker
    (projected_binding (key_call api) (λ _, tt)).

  Definition tls_reinit_api api := reinit_spec
    (projected_binding (λ _ : unit, Call (Val api) []) (λ _, tt)).

  Definition clear_get_post k q old v : iProp Σ :=
    (∃ next, ⌜cleared_value policy NULL_loc old next⌝ ∗
      ⌜local_value v next⌝ ∗ access key running cell k q 0 worker next)%I.

  Lemma wp_clear_get_calls clear get k q old :
    tls_clear_api clear -∗ tls_get_api get -∗ access key running cell k q 0 worker old -∗
    WP key_call clear k {{ _, WP key_call get k {{ clear_get_post k q old }} }}.
  Proof.
    exact (clear_get_calls policy key running cell NULL_loc local_value
      (projected_binding (key_call clear) (λ _, tt))
      (projected_binding (key_call get) id) worker k q old).
  Qed.

  Lemma reliable_clear k q old v :
    policy = ClearSucceeds -> clear_get_post k q old v -∗
    ⌜val_to_loc v = Some NULL_loc⌝ ∗ access key running cell k q 0 worker NULL_loc.
  Proof.
    iIntros (Hpolicy) "H". iDestruct "H" as (next Hclear Hv) "H".
    rewrite Hpolicy in Hclear. have Heq := cleared_empty _ _ _ Hclear. subst next. iSplit; done.
  Qed.

  Lemma wp_probe_calls create del :
    tls_create_api create -∗ tls_delete_api del -∗
    WP Call (Val create) [] {{ v, ∃ out, ⌜key_result platform out⌝ ∗ ⌜legacy_assigned v out⌝ ∗
      match out with None => True | Some k => WP key_call del k {{ _, freed k }} end }}.
  Proof.
    exact (legacy_probe_calls platform key freed cell NULL_loc legacy_assigned
      (projected_binding (λ _ : unit, Call (Val create) []) id)
      (projected_binding (key_call del) (λ _, tt))).
  Qed.

  Definition probe_post v : iProp Σ :=
    (∃ out, ⌜key_result platform out⌝ ∗ ⌜val_to_Z v i32 = Some (bool_code (bool_decide (is_Some out)))⌝ ∗
       match out with None => True | Some k => freed k end)%I.
End Legacy.
