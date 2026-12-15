From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects TemporaryKey.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Temporary Keyed Realization.

Section Key.
  Context {Σ : gFunctors} {W O E I K A P Q H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : P -> I -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable key : Q -> K -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable allowed : W -> O -> K -> Prop.
  Variable first : I -> effect W O E.
  Variable next : O -> K -> effect W A E.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition tested_post p q input k w out :=
    (argument p input ∗ key q k ∗ ∃ after,
      ⌜temporary_key first next release input k w out after⌝ ∗
      runtime after (pending out))%I.

  (* The constructor and lookup can both run callbacks. The lookup
     takes place in the world returned by the constructor. The saved
     lookup result and the pending exception survive cleanup. *)
  Lemma run_tested make check drop p q input k w :
    ready allowed first input k w ->
    unary_spec runtime argument first (owned_binding denotes owns make) -∗
    keyed_spec runtime receiver key allowed next check -∗
    release_spec runtime denotes owns release drop -∗
    object_loan receiver owns test -∗
    argument p input -∗ key q k -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∃ e, tested_post p q input k w (Raised e)) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run check (h,q) (λ out,
        run drop v (λ _, tested_post p q input k w out))))%I.
  Proof.
    iIntros (Hready) "#Hmake #Hcheck #Hdrop #Hloan Hp Hq Hw".
    iPoseProof ("Hmake" with "Hp Hw") as "H".
    iApply (run_wand make with "H"). iIntros (v) "H".
    iDestruct "H" as ([x|e]) "[Href H]"; iDestruct "H" as (mid Hmake) "[Hp Hw]".
    - iDestruct "Href" as (h Hv) "Howned".
      iDestruct ("Hloan" with "Howned") as "(Htest & Hx & Hback)".
      iRight. iExists h. iFrame "Htest". iSplit; first done.
      iApply (run_keyed runtime receiver key allowed next check h q x k mid _
        (Hready x mid Hmake) with "Hcheck Hx Hq Hw").
      iIntros (out last Hrun) "Hx Hq Hw".
      iDestruct ("Hback" with "Hx") as "Howned".
      iPoseProof ("Hdrop" $! v (Some x) last (pending out) with "[Howned] Hw") as "H".
      { iExists h. by iFrame. }
      iApply (run_wand with "H"). iIntros (_) "H".
      iDestruct "H" as (after Hrelease) "Hw". rewrite /tested_post. iFrame "Hp Hq".
      iExists after. iFrame. iPureIntro.
      exists (Returned x),mid. split; first done. by exists last.
    - iLeft. iFrame "Href". iExists e. rewrite /tested_post. iFrame "Hp Hq".
      iExists mid. iFrame. iPureIntro. by exists (Raised e),mid.
  Qed.

  Lemma perform_tested make check drop p q input k w :
    ready allowed first input k w ->
    realizable make -> realizable check -> realizable drop ->
    unary_spec runtime argument first (owned_binding denotes owns make) -∗
    keyed_spec runtime receiver key allowed next check -∗
    release_spec runtime denotes owns release drop -∗
    object_loan receiver owns test -∗
    argument p input -∗ key q k -∗ runtime w None ==∗
    ∃ out, tested_post p q input k w out.
  Proof.
    iIntros (Hready Hmake Hcheck Hdrop) "Hmake Hcheck Hdrop Hloan Hp Hq Hw".
    iPoseProof (run_tested make check drop p q input k w Hready
      with "Hmake Hcheck Hdrop Hloan Hp Hq Hw") as "H".
    iMod (Hmake p _ with "H") as (v) "[[_ H]|H]".
    - iDestruct "H" as (e) "H". by iExists (Raised e).
    - iDestruct "H" as (h _) "[_ H]".
      iMod (Hcheck (h,q) _ with "H") as (out) "H".
      iMod (Hdrop v _ with "H") as (_) "H". by iExists out.
  Qed.
End Key.
