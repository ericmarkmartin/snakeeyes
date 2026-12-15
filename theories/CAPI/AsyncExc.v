From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI AsyncExc.
From SnakeEyes.Iris Require Import Contract AsyncExc.
From SnakeEyes.CAPI Require Import Reference Binding Status.

Definition async_key (k : val) key := val_to_Z k u64 = Some key.
Definition async_match (v : val) hit := val_to_Z v i32 = Some (bool_code hit).
Definition async_call (api : loc) (k : val) (p : loc) :=
  Call (Val api) [Val k; Val p].

Section Requests.
  Context {W I O E : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : async_model W T I O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition async_binding api : binding Σ (val * loc) val :=
    projected_binding (λ kp, async_call api kp.1 kp.2) id.

  Definition set_async_api api : iProp Σ :=
    async_spec model worker ops runtime (live_argument receiver) async_key async_match (async_binding api).

  Definition cancel_api (api : loc) : iProp Σ :=
    cancel_spec model worker ops runtime async_key async_match
      (projected_binding (λ k, Call (Val api) [Val k]) id).

  Lemma wp_cancel_call api k t i key err w :
    async_key k key -> may_request model worker ops t i key w ->
    set_async_api api -∗ runtime w err -∗
    WP async_call api k NULL_loc {{ request_post model worker ops runtime async_match t i key None err w }}.
  Proof.
    iIntros (Hkey Hcan) "#Hapi Hw".
    iApply (cancel_call model worker ops runtime (live_argument receiver) async_key async_match
      (async_binding api) NULL_loc k t i key err w Hkey Hcan with "Hapi [] Hw"). done.
  Qed.

  Definition cancelled p t i key next err w v : iProp Σ :=
    (live_argument receiver p next ∗ cancel_post model worker ops runtime async_match t i key next err w v)%I.

  Lemma wp_two_calls api k p t i key next err w :
    async_key k key -> may_request model worker ops t i key w ->
    (∀ hit mid, request model worker ops t i key next err w hit mid -> protected ops i key mid) ->
    set_async_api api -∗ live_argument receiver p next -∗ runtime w err -∗
    WP async_call api k p {{ _, WP async_call api k NULL_loc {{ cancelled p t i key next err w }} }}.
  Proof.
    iIntros (Hkey Hcan Hsafe) "#Hapi Hp Hw".
    iApply (replace_and_cancel model worker ops runtime (live_argument receiver) async_key async_match
      (async_binding api) NULL_loc k p t i key next err w Hkey Hcan Hsafe with "Hapi Hp [] Hw"). done.
  Qed.
End Requests.
