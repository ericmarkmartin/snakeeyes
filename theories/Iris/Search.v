From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Search.
From SnakeEyes.Iris Require Import Contract Keyed.
Local Open Scope Z_scope.

Section Search.
  Context {Σ : gFunctors} {W O E H Cursor : Type}.
  Variable maximum : Z.
  Variable model : search_model W O Cursor E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Let action := search_call maximum model.

  Definition search_spec op :=
    keyed_spec runtime receiver receiver (λ _ _ _, True%type) (action op).

  Lemma run_search_result op api p q seq needle w :
    0 <= maximum ->
    search_spec op api -∗ receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    run api (p,q) (λ out, ∃ after,
      ⌜match out with Returned n => search_bound maximum op n | Raised _ => True end⌝ ∗
      receiver p seq ∗ receiver q needle ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hm) "Hapi Hp Hq Hw".
    iApply (run_keyed with "Hapi Hp Hq Hw"); first done.
    iIntros (out after Hstep) "Hp Hq Hw".
    iExists after. iFrame. by iPureIntro; apply (search_result Hm Hstep).
  Qed.

  Definition count_post p q seq needle w out : iProp Σ :=
    (∃ after, ⌜count_if_present maximum model seq needle w out after⌝ ∗
      receiver p seq ∗ receiver q needle ∗ runtime after (pending_error out))%I.

  Lemma run_count_if_present test count p q seq needle w :
    0 <= maximum ->
    search_spec Contains test -∗ search_spec Count count -∗
    receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    run test (p,q) (λ out,
      (⌜out = Returned 0 ∨ ∃ e, out = Raised e⌝ ∗ count_post p q seq needle w out) ∨
      (⌜out = Returned 1⌝ ∗ run count (p,q) (count_post p q seq needle w)))%I.
  Proof.
    iIntros (Hm) "Htest Hcount Hp Hq Hw".
    iApply (run_keyed with "Htest Hp Hq Hw"); first done.
    iIntros (out mid Hstep) "Hp Hq Hw". destruct out as [n|e].
    - destruct (search_result Hm Hstep) as [-> | ->].
      + iLeft. iSplit; first by iPureIntro; left.
        iExists mid. iFrame. iPureIntro. apply count_if_present_cases; first done. by left.
      + iRight. iSplit; first done.
        iApply (run_keyed with "Hcount Hp Hq Hw"); first done.
        iIntros (out after Hsearch) "Hp Hq Hw". iExists after. iFrame.
        iPureIntro. apply count_if_present_cases; first done. right. right. eauto.
    - iLeft. iSplit; first by iPureIntro; right; eauto.
      iExists mid. iFrame. iPureIntro. apply count_if_present_cases; first done.
      right. left. eauto.
  Qed.
End Search.
