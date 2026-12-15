From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result PendingCalls.
From SnakeEyes.Iris Require Import Contract PendingCalls.
From SnakeEyes.CAPI Require Import Unary Binary Status Binding.

(* A rejected enqueue returns -1 and preserves the error indicator.
   A pump returning -1 propagates an exception. *)
Definition enqueue_status v (ok : bool) := val_to_Z v i32 = Some (if ok then 0 else -1).

Section Pending.
  Context {W Internal E : Type} `{!refinedcG Σ}.
  Variable model : pending_model W loc loc Internal E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ready : iProp Σ.
  Variable accepted completed : loc -> loc -> iProp Σ.

  Definition callback_binding : binding Σ (loc * loc) (api_result unit E) :=
    int_binding status_code (λ arg, call_ptr arg.1 arg.2).
  Definition callback_spec := pending_callback model runtime completed callback_binding.

  Definition add_pending_api api :=
    add_spec model runtime ready accepted completed enqueue_status callback_binding
      (projected_binding (λ arg, call_pair api arg.1 arg.2) id).

  Definition make_pending_api (api : loc) := make_spec model runtime
    (int_binding status_code (λ _ : unit, Call (Val api) [])).

  Definition make_reply w v : iProp Σ :=
    (∃ out, ⌜val_to_Z v i32 = Some (encode_result status_code (-1) out).1⌝ ∗
      make_post model runtime w out)%I.

  Lemma make_elsewhere api w :
    attached model w -> main_thread model w = false ->
    make_pending_api api -∗ runtime w None -∗
    WP Call (Val api) [] {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime w None }}.
  Proof.
    iIntros (Hattached Hoff) "Hapi Hw".
    iPoseProof (make_other_thread model runtime
      (int_binding status_code (λ _ : unit, Call (Val api) [])) w Hattached Hoff
      with "Hapi Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "[%Hout Hw]". subst out. iSplit; done.
  Qed.

  Definition submitted_post f a P w v : iProp Σ :=
    (ready ∗ ((accepted f a ∗ make_reply w v) ∨
      (⌜val_to_Z v i32 = Some 1⌝ ∗ callback_spec f a P ∗ P ∗ runtime w None)))%I.

  Lemma wp_submit_make_calls add (make : loc) f a P w :
    attached model w ->
    add_pending_api add -∗ make_pending_api make -∗ ready -∗ callback_spec f a P -∗ P -∗
    runtime w None -∗
    WP call_pair add f a {{ v, ready ∗ ∃ ok, ⌜enqueue_status v ok⌝ ∗
      if ok then accepted f a ∗ WP Call (Val make) [] {{ make_reply w }}
      else callback_spec f a P ∗ P ∗ runtime w None }}.
  Proof.
    exact (submit_make_calls model runtime ready accepted completed enqueue_status callback_binding
      (projected_binding (λ arg, call_pair add arg.1 arg.2) id)
      (int_binding status_code (λ _ : unit, Call (Val make) [])) f a P w).
  Qed.

  Lemma submit_error f a P w v :
    val_to_Z v i32 = Some (-1) -> submitted_post f a P w v -∗
    ready ∗ accepted f a ∗ ∃ e after, ⌜make_pending model w (Raised e) after⌝ ∗
      ⌜attached model after⌝ ∗ runtime after (Some e).
  Proof.
    iIntros (Hv) "[$ [[Haccepted H]|[%Hbad _]]]"; last congruence.
    iFrame "Haccepted". iDestruct "H" as (out Hcode) "H".
    destruct out as [[]|e]; first by change (val_to_Z v i32 = Some 0) in Hcode; congruence.
    by iExists e.
  Qed.
End Pending.
