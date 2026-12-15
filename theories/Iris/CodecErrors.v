From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Text UnicodeErrors CodecErrors.
From SnakeEyes.Iris Require Import Contract.

Section CodecErrors.
  Context {Σ : gFunctors} {W O E H : Type} {m : Z}.
  Variable model : handler_model W O E m.
  Variable int_max : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  (* Ownership of the returned object belongs to the binding. *)
  Definition handler_spec op (entry : binding Σ H (api_result O E)) :=
    (□ ∀ p x w, ⌜admissible model op int_max x w⌝ -∗ receiver p x -∗ runtime w None -∗
      run entry p (unary_post runtime receiver (handle model op) p x w))%I.

  Lemma run_strict entry p x w :
    handler_spec Strict entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, receiver p x ∗
      ∃ e after, ⌜out = Raised e⌝ ∗ runtime after (Some e))%I.
  Proof.
    iIntros "#Hapi Hp Hw".
    iPoseProof ("Hapi" with "[] Hp Hw") as "Hcall"; first by iPureIntro; unfold admissible; intros.
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hstrict) "[$ Hw]".
    destruct (strict_raises _ _ _ _ _ Hstrict) as [e ->]. iExists e, after. by iFrame.
  Qed.

  Let um := unicode model.

  Lemma run_ignore_after_set entry p x w e n mid input data :
    set_position um DecodeError End x e n w mid ->
    read_member um DecodeError Input w e = Returned (input, data) ->
    handler_spec Ignore entry -∗ receiver p x -∗ runtime mid None -∗
    run entry p (λ out, receiver p x ∗ ∃ after,
      ⌜match out with
       | Returned result => answer_view model after result []
           (clip End (Text.character_count data) (ssize_value n))
       | Raised _ => True
       end⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hset Hinput) "#Hapi Hp Hw".
    iPoseProof ("Hapi" with "[] Hp Hw") as "Hcall"; first by iPureIntro; unfold admissible; intros.
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hignore) "[$ Hw]". iExists after. iFrame. iPureIntro.
    destruct out; last done. eapply ignore_after_set; eassumption.
  Qed.
End CodecErrors.
