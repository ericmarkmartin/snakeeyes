From Stdlib Require Import List.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text CodecRegistry.
From SnakeEyes.Iris Require Import Contract.

Section Registry.
  Context {Σ : gFunctors} {W O E H B : Type}.
  Variable model : registry_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable bytes : B -> text -> iProp Σ.
  Variable optional : B -> option text -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition path_spec op (entry : binding Σ H (api_result unit E)) :=
    unary_spec runtime receiver (change_path model op) entry.

  Definition probe_spec (entry : binding Σ B (api_result bool E)) :=
    unary_spec runtime bytes (known model) entry.

  Definition component_spec dir (entry : binding Σ B result) :=
    unary_spec runtime bytes (select model dir) entry.

  Definition handler_spec (entry : binding Σ B result) :=
    unary_spec runtime optional (lookup_error model) entry.

  Definition install_spec (entry : binding Σ (B * H) (api_result unit E)) :=
    unary_spec runtime
      (λ p arg, bytes p.1 arg.1 ∗ receiver p.2 arg.2)%I
      (λ arg, register_error model arg.1 arg.2) entry.

  Definition incremental_spec dir (entry : binding Σ (B * B) result) :=
    unary_spec runtime
      (λ p arg, bytes p.1 arg.1 ∗ optional p.2 arg.2)%I
      (λ arg, incremental model dir arg.1 arg.2) entry.

  Definition stream_spec dir (entry : binding Σ (B * H * B) result) :=
    unary_spec runtime
      (λ p arg, bytes p.1.1 arg.1.1 ∗ receiver p.1.2 arg.1.2 ∗ optional p.2 arg.2)%I
      (λ arg, stream model dir arg.1.1 arg.1.2 arg.2) entry.

  Definition convert_spec dir (entry : binding Σ (H * B * B) result) :=
    unary_spec runtime
      (λ p arg, receiver p.1.1 arg.1.1 ∗ bytes p.1.2 arg.1.2 ∗ optional p.2 arg.2)%I
      (λ arg, convert model dir arg.1.2 arg.1.1 arg.2) entry.

  Lemma run_absent entry p f w :
    ~ In f (search_path model w) ->
    path_spec Unregister entry -∗ receiver p f -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned tt⌝ ∗ receiver p f ∗ runtime w None)%I.
  Proof.
    iIntros (Habsent) "Hentry Hp Hw".
    iApply (run_unary_known runtime receiver _ entry p f w (Returned tt) w
      with "Hentry Hp Hw"). intros out after. by apply unregister_absent.
  Qed.

  Lemma run_probe entry p name w :
    probe_spec entry -∗ bytes p name -∗ runtime w None -∗
    run entry p (λ out, bytes p name ∗ ∃ b after,
      ⌜out = Returned b⌝ ∗ ⌜known model name w out after⌝ ∗ runtime after None)%I.
  Proof.
    iIntros "Hentry Hp Hw". iApply (run_unary with "Hentry Hp Hw").
    iIntros (out after Hknown) "Hp Hw". iFrame "Hp".
    destruct (known_total _ _ _ _ _ Hknown) as [b ->]. iExists b, after. by iFrame.
  Qed.

  (* A replaced handler may run a finalizer. When no old handler was
     present, lookup immediately after registration sees exactly f. *)
  Lemma run_fresh entry p name f w mid :
    handlers model w name = None -> register_error model name f w (Returned tt) mid ->
    handler_spec entry -∗ optional p (Some name) -∗ runtime mid None -∗
    run entry p (λ out, optional p (Some name) ∗ ∃ after,
       ⌜match out with Returned obj => obj = f ∧ after = mid | Raised _ => True end⌝ ∗
       runtime after (pending_error out))%I.
  Proof.
    iIntros (Hfresh Hset) "Hentry Hp Hw".
    iApply (run_unary with "Hentry Hp Hw"). iIntros (out after Hlookup) "Hp Hw". iFrame "Hp".
    iExists after. iFrame. iPureIntro. destruct out; last done.
    eapply fresh_handler; eassumption.
  Qed.
End Registry.
