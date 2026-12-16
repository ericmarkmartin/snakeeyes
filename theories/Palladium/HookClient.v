From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls.
From SnakeEyes.Palladium Require Import DescriptorContract UseResult GetterHeap
  HookStackGraph HookStackLookup HookStackOutcome HookStackContract.

(* These client proofs can use either the registered service or a
   wrapper. They require only the public lookup contract. The same
   name obtains a different answer on the second read, and both name
   roots are accounted for on successful and exceptional paths. *)
Section Client.
  Context {Σ : gFunctors}.
  Variable runtime : hook_state -> option nat -> iProp Σ.
  Variable hold : nat -> iProp Σ.
  Variable fn : nat.
  Variable entry : binding Σ (nat * list nat) (api_result nat nat).
  Local Notation spec a := (hook_query a runtime hold entry fn).
  Local Notation state := (registered_state runtime hold fn).
  Local Notation read := (registered_pair fn entry).
  Local Notation client := (use_result read).

  Theorem recover_and_read :
    spec true -∗ hold 2 -∗ hold 6 -∗ state (Installed true,0) None -∗
    run client (2,6) (λ p, ⌜p = (Some 6,Returned 13)⌝ ∗ hold 2 ∗ hold 6 ∗
      hold 6 ∗ hold 13 ∗ state (Replaced,1) None).
  Proof.
    apply (use_returned state hold hold (public_lookup true) read 2 6 (Installed true,0)
      6 (Replaced,1) (Returned 13) (Replaced,1)).
    - intros r t. rewrite -service_lookup. exact (first_read_at true (Installed true,0) r t).
    - intros r t. rewrite -service_lookup. exact (first_read_at true (Replaced,1) r t).
  Qed.

  Theorem reread_missing accept b :
    spec accept -∗ hold 2 -∗ hold 12 -∗ state (Installed b,0) None -∗
    run client (2,12) (λ p, ⌜p = (Some 12,Raised 15)⌝ ∗ hold 2 ∗ hold 12 ∗
      hold 12 ∗ state (Installed b,2) (Some 15)).
  Proof.
    iIntros "#H Hx Hname Hw".
    iApply (run_wand with "[Hx Hname Hw]").
    - iApply (use_returned state hold hold (public_lookup accept) read 2 12 (Installed b,0)
        12 (Installed b,1) (Raised 15) (Installed b,2) with "H Hx Hname Hw").
      + intros r t. rewrite -variable_lookup. exact (proj1 (cleanup_rebinds accept b) r t).
      + intros r t. rewrite -variable_lookup. exact (proj2 (cleanup_rebinds accept b) r t).
    - iIntros (p) "(-> & Hx & Hname & Hy & _ & Hu)". by iFrame.
  Qed.

  Theorem first_error :
    spec false -∗ hold 2 -∗ hold 6 -∗ state (Installed true,0) None -∗
    run client (2,6) (λ p, ⌜p = (None,Raised 7)⌝ ∗ hold 2 ∗ hold 6 ∗ state (Replaced,0) (Some 7)).
  Proof.
    apply (use_failed state hold hold (public_lookup false) read 2 6 (Installed true,0)
      7 (Replaced,0)).
    intros r t. rewrite -service_lookup. exact (first_read_at false (Installed true,0) r t).
  Qed.

  Theorem aliased_name accept w :
    spec accept -∗ hold 2 -∗ hold 2 -∗ state w None -∗
    run client (2,2) (λ p, ⌜p = (None,Raised 31)⌝ ∗ hold 2 ∗ hold 2 ∗ state w (Some 31)).
  Proof.
    apply (use_failed state hold hold (public_lookup accept) read 2 2 w 31 w).
    intros r t. rewrite -variable_lookup. apply ill_typed_at.
  Qed.
End Client.
