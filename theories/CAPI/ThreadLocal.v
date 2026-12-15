From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadLocal.
From SnakeEyes.Iris Require Import Contract ThreadLocal.
From SnakeEyes.CAPI Require Import Unary Binary Status Binding.

(* Pinned pthread status codes carry no Python exception indicator. *)
Definition local_status v (ok : bool) := val_to_Z v i32 = Some (if ok then 0 else -1).
Definition local_created v b := val_to_Z v i32 = Some (bool_code b).
Definition local_value v p := val_to_loc v = Some p.

Section Local.
  Context {K : Type} `{Countable Native, !refinedcG Σ}.
  Variable address : K -> loc.
  Variable key : K -> Qp -> key_phase -> iProp Σ.
  Variable freed : K -> iProp Σ.
  Variable running : worker_id Native -> iProp Σ.
  Variable cell : K -> nat -> worker_id Native -> loc -> iProp Σ.
  Variable worker : worker_id Native.
  Implicit Types (api : loc) (k : K) (q : Qp) (n : nat) (st : key_phase).

  Definition tss_pointer v (out : option K) : iProp Σ :=
    (⌜pointer_value v (address <$> out)⌝ ∗ wp_if_precond (default NULL_loc (address <$> out)))%I.

  Definition tss_alloc_api api := local_alloc_spec key tss_pointer
    (projected_binding (λ _ : unit, Call (Val api) []) id).

  Definition tss_free_api api := local_free_spec key freed
    (projected_binding (λ out, call_ptr api (default NULL_loc (address <$> out))) (λ _, tt)).

  Definition tss_created_api api := local_is_created_spec key local_created
    (projected_binding (λ k, call_ptr api (address k)) id).

  Definition tss_create_api api := local_create_spec key cell NULL_loc local_status
    (projected_binding (λ k, call_ptr api (address k)) id).

  Definition tss_delete_api api := local_delete_spec key
    (projected_binding (λ k, call_ptr api (address k)) (λ _, tt)).

  Definition tss_set_api api := local_set_spec key running cell local_status worker
    (projected_binding (λ arg, call_pair api (address arg.1) arg.2) id).

  Definition tss_get_api api := local_get_spec key running cell local_value worker
    (projected_binding (λ k, call_ptr api (address k)) id).

  Lemma wp_refresh_calls del create k st workers :
    tss_delete_api del -∗ tss_create_api create -∗ key k 1 st -∗
    WP call_ptr del (address k) {{ _, WP call_ptr create (address k) {{
      creation_post key cell NULL_loc local_status k (after_delete st) workers }} }}.
  Proof.
    exact (refresh_calls key cell NULL_loc local_status
      (projected_binding (λ k, call_ptr del (address k)) (λ _, tt))
      (projected_binding (λ k, call_ptr create (address k)) id) k st workers).
  Qed.

  Lemma wp_put_calls set get k q n old a :
    tss_set_api set -∗ tss_get_api get -∗ access key running cell k q n worker old -∗
    WP call_pair set (address k) a {{ v, ∃ ok, ⌜local_status v ok⌝ ∗
      if ok then WP call_ptr get (address k) {{ z,
        ⌜local_value z a⌝ ∗ access key running cell k q n worker a }}
      else access key running cell k q n worker old }}.
  Proof.
    exact (put_calls key running cell local_status local_value
      (projected_binding (λ arg, call_pair set (address arg.1) arg.2) id)
      (projected_binding (λ k, call_ptr get (address k)) id) worker k q n old a).
  Qed.

  Definition put_post k q n old a v : iProp Σ :=
    (∃ ok : bool, ⌜local_value v (if ok then a else NULL_loc)⌝ ∗
      access key running cell k q n worker (stored_value old a ok))%I.

  Lemma put_nonnull k q n old a v :
    val_to_loc v <> Some NULL_loc -> put_post k q n old a v -∗
    ⌜val_to_loc v = Some a⌝ ∗ access key running cell k q n worker a.
  Proof.
    iIntros (Hnonzero) "H". iDestruct "H" as (ok Hv) "H". destruct ok; last done. iSplit; done.
  Qed.
End Local.
