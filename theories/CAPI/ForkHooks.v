From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ForkHooks.
From SnakeEyes.Iris Require Import Contract ForkHooks.
From SnakeEyes.CAPI Require Import Binding.

Definition fork_status v n := val_to_Z v i32 = Some n.

Lemma branch_test branch :
  bool_decide (fork_number branch <> 0) = negb (in_child branch).
Proof. by destruct branch. Qed.

Section Fork.
  Context {W F O E : Type} `{!refinedcG Σ}.
  Variable model : fork_model W F O E.
  Variable runtime frozen : W -> iProp Σ.
  Variable waiting : fork_branch -> W -> iProp Σ.
  Implicit Types (api : loc).

  Definition hook_binding api :=
    projected_binding (λ _ : unit, Call (Val api) []) (λ _, tt).

  Definition before_api api := before_spec model runtime frozen (hook_binding api).
  Definition after_api child api := after_spec model runtime waiting child (hook_binding api).

  Definition host_fork api := duplicate_spec model frozen waiting fork_status
    (projected_binding (λ _ : unit, Call (Val api) []) id).

  Definition fork_reply w v : iProp Σ :=
    (∃ branch, ⌜fork_status v (fork_number branch)⌝ ∗ fork_post model runtime w branch)%I.

  Lemma wp_fork_calls before duplicate parent child w :
    main_ready model w ->
    before_api before -∗ host_fork duplicate -∗ after_api false parent -∗
    after_api true child -∗ runtime w -∗
    WP Call (Val before) [] {{ _, WP Call (Val duplicate) [] {{ v, ∃ branch,
      ⌜fork_status v (fork_number branch)⌝ ∗
      WP Call (Val (if in_child branch then child else parent)) [] {{ _, fork_post model runtime w branch }}
    }} }}.
  Proof.
    iIntros (Hmain) "Hbefore Hcopy Hparent Hchild Hw".
    iPoseProof (fork_calls model runtime frozen waiting fork_status
      (hook_binding before) (projected_binding (λ _ : unit, Call (Val duplicate) []) id)
      (hook_binding parent) (hook_binding child) w Hmain
      with "Hbefore Hcopy Hparent Hchild Hw") as "H".
    iApply (wp_wand with "H"). iIntros (u) "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (branch Hv) "H". iExists branch. iSplit; first done.
    by destruct (in_child branch).
  Qed.

  Lemma fork_failed w v :
    fork_status v (-1) -> fork_reply w v -∗
    ∃ after, ⌜fork_step model w FailedFork after⌝ ∗ runtime after.
  Proof.
    iIntros (Hfailed) "H". iDestruct "H" as (branch Hv) "H".
    have Hbranch : branch = FailedFork.
    { apply branch_unique. unfold fork_status in *. simpl. congruence. }
    by subst branch.
  Qed.
End Fork.
