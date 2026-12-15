From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Integer.
From SnakeEyes.Iris Require Import Contract Indicator.
Local Open Scope Z_scope.

Section Integer.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable maximum : Z.
  Variable payload : W -> O -> option Z.
  Variable raise_error : conversion_error -> W -> E -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition convert x w (out : api_result (py_ssize_t maximum) E) after :=
    match as_ssize maximum (payload w x) with
    | Returned n => out = Returned n ∧ after = w
    | Raised why => ∃ e, out = Raised e ∧ raise_error why w e after
    end.

  Definition as_ssize_spec := unary_spec runtime receiver convert.

  Lemma run_known entry p x w n :
    payload w x = Some n -> -(maximum + 1) <= n <= maximum ->
    as_ssize_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜∃ r, out = Returned r ∧ ssize_value r = n⌝ ∗
      receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hpayload Hbounds) "Hapi Hp Hw".
    iApply (run_unary with "Hapi Hp Hw"). iIntros (out after Hout) "$ Hw".
    destruct (as_ssize_fits _ _ Hbounds) as [r [Hr Hvalue]].
    rewrite /convert Hpayload Hr in Hout. destruct Hout as [-> ->].
    iFrame. iPureIntro. by exists r.
  Qed.

  Context {V T : Type}.
  Variable exception_type : W -> E -> T.
  Variable denotes : V -> option T -> Prop.

  Definition probe_post p x w v :=
    (receiver p x ∗ match as_ssize maximum (payload w x) with
     | Returned _ => ⌜denotes v None⌝ ∗ runtime w None
     | Raised why => ∃ e after, ⌜raise_error why w e after⌝ ∗
         ⌜observed exception_type denotes after (Some e) v⌝ ∗ runtime after (Some e)
     end)%I.

  Lemma run_conversion_probe entry probe p x w :
    as_ssize_spec entry -∗ occurred_spec runtime exception_type denotes probe -∗
    receiver p x -∗ runtime w None -∗
    run entry p (λ _, run probe tt (probe_post p x w)).
  Proof.
    iIntros "Hapi Hprobe Hp Hw".
    iPoseProof (run_probe runtime exception_type denotes receiver convert entry probe p x w
      with "Hapi Hprobe Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iApply (run_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (after [Hstep Hv]) "Hw". rewrite /probe_post. iFrame "Hp".
    unfold convert in Hstep. destruct (as_ssize maximum (payload w x)) as [n|why].
    - destruct Hstep as [-> ->]. by iFrame.
    - destruct Hstep as [e [-> Herror]]. iExists e, after. by iFrame.
  Qed.
End Integer.
