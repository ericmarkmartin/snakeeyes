From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadStart.
From SnakeEyes.Iris Require Import Contract ThreadStart.
From SnakeEyes.CAPI Require Import Unary Binary Binding ThreadLocks.

Definition returned_id v n := val_to_Z v u64 = Some n.

Section Start.
  Context {Native : Type} `{!refinedcG Σ}.
  Variable profile : id_profile.
  Variable ident : worker_id Native -> Z.
  Variable ready : iProp Σ.
  Variable detached finished safe : worker_id Native -> iProp Σ.
  Variable issued : worker_id Native -> loc -> loc -> iProp Σ.

  (* The detached worker ticket identifies the caller of a callback.
     Only the function pointer and argument occur in the C call. *)
  Definition worker_binding : binding Σ (worker_id Native * loc * loc) unit :=
    projected_binding (λ arg : worker_id Native * loc * loc, call_ptr arg.1.2 arg.2) (λ _, tt).
  Definition start_api api :=
    start_spec profile ident returned_id ready detached finished issued worker_binding
      (projected_binding (λ arg : loc * loc, call_pair api arg.1 arg.2) id).
  Definition exit_api (api : loc) :=
    exit_spec detached safe (projected_binding (λ _ : unit, Call (Val api) []) (λ _, tt)).

  Lemma failed_start f a P v :
    profile = ReservedFailure -> returned_id v invalid_thread_id ->
    launch_post profile ident returned_id ready detached finished issued worker_binding f a P v -∗
    ready ∗ callback detached finished worker_binding f a P ∗ P.
  Proof.
    intros Hprofile Hv. apply start_failed; first done. unfold returned_id in *. congruence.
  Qed.

  Variable share held : loc -> Qp -> iProp Σ.
  Variable protected : iProp Σ.

  (* Completion transfers the restored lock share to the host. It can
     be delivered to a waiter by a separate completion protocol. *)
  Definition released h q w : iProp Σ := (detached w ∗ share h q)%I.

  Lemma release_callback notify h q :
    release_api share held protected notify -∗
    callback detached (released h q) worker_binding notify h (held h q ∗ protected)%I.
  Proof.
    iIntros "#Hnotify" (w) "Hw [Hheld HP]".
    iPoseProof ("Hnotify" $! h q with "Hheld HP") as "H".
    iApply (wp_wand with "H"). iIntros (v) "Hshare". by iFrame.
  Qed.

  Definition transfer_post notify h q v : iProp Σ :=
    (ready ∗ ∃ out, ⌜reportable ident profile out⌝ ∗ ⌜returned_id v (reported_id ident out)⌝ ∗
      match out with Some w => issued w notify h | None => held h q ∗ protected end)%I.

  Lemma transfer_calls api notify h q :
    start_spec profile ident returned_id ready detached (released h q) issued worker_binding
      (projected_binding (λ arg : loc * loc, call_pair api arg.1 arg.2) id) -∗
    release_api share held protected notify -∗ ready -∗ held h q -∗ protected -∗
    WP call_pair api notify h {{ transfer_post notify h q }}.
  Proof.
    iIntros "#Hstart Hnotify Hready Hheld HP".
    iPoseProof (release_callback notify h q with "Hnotify") as "Hcb".
    iPoseProof ("Hstart" $! notify h (held h q ∗ protected)%I
      with "Hready Hcb [$Hheld $HP]") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out Hcan Hret) "H".
    iExists out. iSplit; first done. iSplit; first done.
    destruct out; first done. by iDestruct "H" as "[_ H]".
  Qed.
End Start.
