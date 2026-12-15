From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ImportCache RelativeNames ImportLevel ImportHooks.
From SnakeEyes.Iris Require Import Contract.

Section Hooks.
  Context {Σ : gFunctors} {W A O P E H S : Type}.
  Variable m : hooks W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Let reg := registry (resolution (engine m)).

  Definition import_spec := unary_spec runtime receiver (import_key_object m).
  Definition bytes_spec := unary_spec runtime bytes (import_module m).
  Definition no_block_spec := unary_spec runtime bytes (no_block m).
  Definition reload_spec := unary_spec runtime receiver (reload m).

  Definition cache_source key (out : api_result O E) :=
    match out with
    | Returned obj => exists before after, find reg key before (Returned (Some obj)) after
    | Raised _ => True
    end.

  Lemma run_imported entry p key w :
    import_spec entry -∗ receiver p key -∗ runtime w None -∗
    run entry p (λ out, ⌜cache_source key out⌝ ∗
      unary_post runtime receiver (import_key_object m) p key w out)%I.
  Proof.
    iIntros "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hout) "Hp Hw". iSplit; last by iExists after; iFrame.
    iPureIntro. destruct out as [obj|e]; last done.
    destruct (imported _ _ _ _ _ Hout) as
      (fromlist & g & b & f & x & before & called & released & found & _ & _ & Hfind & _).
    by exists released, found.
  Qed.

  Lemma run_warning_error entry p raw w :
    (forall x mid, ~ deprecate m w (Returned x) mid) ->
    no_block_spec entry -∗ bytes p raw -∗ runtime w None -∗
    run entry p (λ out, bytes p raw ∗ ∃ e after, ⌜out = Raised e⌝ ∗
      ⌜deprecate m w (Raised e) after⌝ ∗ runtime after (Some e))%I.
  Proof.
    iIntros (Hfail) "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hout) "$ Hw".
    destruct (warning_first _ _ _ _ _ Hfail Hout) as [e [-> Hwarn]].
    iExists e, after. by iFrame.
  Qed.
End Hooks.
