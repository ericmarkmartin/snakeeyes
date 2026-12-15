From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dictionary Lookup.
From SnakeEyes.Iris Require Import Contract Effects Keyed.

Section Lookup.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.

  Definition valid_key kind w k := match kind with Attribute => unicode w k | Item => True end.
  Definition valid kind w (_ : O) k := valid_key kind w k.

  Definition get_spec kind :=
    keyed_spec runtime receiver receiver (valid kind) (get model kind).
  Definition optional_spec kind :=
    keyed_spec runtime receiver receiver (valid kind) (optional_lookup model kind).
  Definition presence_spec kind policy :=
    keyed_spec runtime receiver receiver (valid kind) (λ x k w, presence model kind x k w policy).

  Lemma run_exact_item (tables : dict_model W O E) entry p q x k w :
    dictionary_route model tables w x ->
    optional_spec Item entry -∗ receiver p x -∗ receiver q k -∗ runtime w None -∗
    run_effect runtime entry (p,q) (lookup_value tables x k) w (λ _ _, receiver p x ∗ receiver q k)%I.
  Proof.
    iIntros (Hroute) "#Hapi Hp Hq Hw".
    iApply (run_wand with "(Hapi [//] Hp Hq Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "H". iExists after. iFrame. iPureIntro.
    by rewrite -(exact_item model tables w x k Hroute).
  Qed.

  Lemma run_reporting_presence kind entry p q x k w :
    valid_key kind w k ->
    presence_spec kind ReportUnraisable entry -∗ receiver p x -∗ receiver q k -∗ runtime w None -∗
    run entry (p,q) (λ out, receiver p x ∗ receiver q k ∗
      ∃ b after, ⌜out = Returned b ∧ presence model kind x k w ReportUnraisable out after⌝ ∗
        runtime after None)%I.
  Proof.
    intros Hvalid. apply (run_keyed_success runtime receiver receiver (valid kind)
      (λ x k w, presence model kind x k w ReportUnraisable) entry p q x k w Hvalid).
    intros out after. apply reported_success.
  Qed.

  (* A checked false result identifies an actual miss. The reporting
     variant can also return false after calling an unraisable hook. *)
  Lemma run_checked_presence kind entry p q x k w :
    valid_key kind w k ->
    presence_spec kind Propagate entry -∗ receiver p x -∗ receiver q k -∗ runtime w None -∗
    run entry (p,q) (λ out, receiver p x ∗ receiver q k ∗
      ∃ after, ⌜presence model kind x k w Propagate out after ∧
        (out = Returned false -> optional_lookup model kind x k w (Returned None) after)⌝ ∗
        runtime after (pending_error out))%I.
  Proof.
    iIntros (Hvalid) "Hapi Hp Hq Hw".
    iApply (run_keyed runtime receiver receiver (valid kind)
      (λ x k w, presence model kind x k w Propagate) entry p q x k w _ Hvalid
      with "Hapi Hp Hq Hw").
    iIntros (out after Hout) "$ $ Hw". iExists after. iFrame. iPureIntro.
    split; [exact Hout|intros ->; by apply checked_absence].
  Qed.
End Lookup.
