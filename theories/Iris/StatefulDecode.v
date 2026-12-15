From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text StatefulDecode.
From SnakeEyes.Iris Require Import Contract.

Section Decode.
  Context {Σ : gFunctors} {W O E A S : Type}.
  Variable model : decoder_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  (* Bindings choose how to supply input and preserve slot contents when
     no count was written. The logical interface uses neither pointers nor
     machine integers. *)
  Variable supplied : A -> S -> request -> iProp Σ.
  Variable restored : A -> S -> request -> option byte_order -> option Z -> iProp Σ.
  Variable enc : encoding.
  Local Notation operation := (binding Σ A (api_result O E)).

  Definition decode_spec (entry : operation) :=
    (□ ∀ a saved req w, supplied a saved req -∗ runtime w None -∗
      run entry a (λ out, ∃ written after,
        ⌜decode model enc req w out written after⌝ ∗
        restored a saved req (order_after enc req) written ∗
        runtime after (pending_error out)))%I.

  Lemma run_invalid entry a saved req w :
    strict model w enc req -> parsed enc req = None ->
    decode_spec entry -∗ supplied a saved req -∗ runtime w None -∗
    run entry a (λ out, restored a saved req (order_after enc req) None ∗
      ∃ e after, ⌜out = Raised e⌝ ∗ runtime after (Some e))%I.
  Proof.
    iIntros (Hstrict Hparse) "#Hentry Ha Hw". iApply (run_wand with "(Hentry Ha Hw)").
    iIntros (out) "H". iDestruct "H" as (written after Hdecode) "[Ha Hw]".
    destruct (decode_invalid _ _ _ _ _ _ _ Hstrict Hparse Hdecode) as [err [-> ->]].
    iFrame "Ha". iExists err, after. by iFrame.
  Qed.

  Lemma run_valid entry a saved req w data rest :
    parsed enc req = Some (data, rest) ->
    decode_spec entry -∗ supplied a saved req -∗ runtime w None -∗
    run entry a (λ out, ∃ written after,
      restored a saved req (order_after enc req) written ∗ runtime after (pending_error out) ∗
      ⌜match out with
        | Returned obj => string_view (strings model) after obj data ∧ written = consumed req rest
        | Raised _ => written = None ∨ written = consumed req rest
        end⌝)%I.
  Proof.
    iIntros (Hparse) "#Hentry Ha Hw". iApply (run_wand with "(Hentry Ha Hw)").
    iIntros (out) "H". iDestruct "H" as (written after Hdecode) "[Ha Hw]".
    iExists written, after. iFrame. iPureIntro. destruct out.
    - eapply decode_valid; eassumption.
    - destruct Hdecode as [_ [_ H]]. by rewrite Hparse in H.
  Qed.
End Decode.
