From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExitCallbacks.
From SnakeEyes.Iris Require Import Contract ExitCallbacks.
From SnakeEyes.CAPI Require Import Binding Unary.

Definition exit_status v (ok : bool) := val_to_Z v i32 = Some (if ok then 0 else -1).
Definition valid_address (f : loc) := f.2 <> 0.

Section Binding.
  Context {W : Type} `{!refinedcG Σ}.
  Variable ops : exit_model W loc.
  Variable runtime host : W -> iProp Σ.
  Variable accepted completed : loc -> iProp Σ.
  Implicit Types (api f g : loc) (P Q : iProp Σ).

  Definition cleanup_binding : binding Σ loc unit :=
    projected_binding (λ f : loc, Call (Val f) []) (λ _, tt).

  Definition cleanup_callback := callback ops host completed cleanup_binding.

  Definition at_exit_api api :=
    register_spec ops runtime host valid_address accepted completed exit_status cleanup_binding
      (projected_binding (λ f, call_ptr api f) id).

  Definition installed_post := pair_post ops runtime host accepted completed cleanup_binding.

  Definition pair_reply f g P Q w v : iProp Σ :=
    (∃ done, ⌜val_to_Z v i32 = Some (count_registered done)⌝ ∗ installed_post f g P Q w done)%I.

  Lemma wp_pair_calls api f g P Q w :
    valid_address f -> valid_address g -> registration_open ops w ->
    at_exit_api api -∗ cleanup_callback f P -∗ P -∗ cleanup_callback g Q -∗ Q -∗ runtime w -∗
    WP call_ptr api f {{ a, ∃ first, ⌜exit_status a first⌝ ∗
      if first then WP call_ptr api g {{ b, ∃ second, ⌜exit_status b second⌝ ∗
        installed_post f g P Q w (if second then Both else FirstOnly) }}
      else installed_post f g P Q w Neither }}.
  Proof.
    exact (pair_calls ops runtime host valid_address accepted completed exit_status cleanup_binding
      (projected_binding (λ f, call_ptr api f) id) f g P Q w).
  Qed.

  Lemma two_registered f g P Q w v :
    val_to_Z v i32 = Some 2 -> pair_reply f g P Q w v -∗
    ∃ after, ⌜exit_stack ops after = g :: f :: exit_stack ops w⌝ ∗
      runtime after ∗ accepted f ∗ accepted g.
  Proof.
    iIntros (Hv) "H". iDestruct "H" as (done Hcode) "H".
    destruct done; simpl in Hcode; try congruence.
    iDestruct "H" as (after Hpair) "H". iExists after. iFrame.
    iPureIntro. exact (pair_stack _ _ _ _ _ _ Hpair).
  Qed.
End Binding.
