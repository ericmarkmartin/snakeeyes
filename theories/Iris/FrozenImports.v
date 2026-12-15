From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Modules ImportCache ImportExecution FrozenImports.
From SnakeEyes.Iris Require Import Contract Effects Reference ImportCache.

Section Frozen.
  Context {Σ : gFunctors} {W A O P E H V S : Type}.
  Variable m : frozen_model W A O P E.
  Let reg := registry (execution m).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable null : H.
  Variable bytes : S -> text -> iProp Σ.
  Local Notation status := (api_result bool E).

  Definition input p (name : option O) : iProp Σ :=
    match name with Some obj => receiver p obj | None => ⌜p = null⌝%I end.

  Definition object_spec (entry : binding Σ H status) : iProp Σ :=
    (□ ∀ p name w, ⌜safe m name w⌝ -∗ input p name -∗ runtime w None -∗
      run_effect runtime entry p (import_frozen m name) w (λ _ _, input p name))%I.

  Definition bytes_spec (entry : binding Σ S status) : iProp Σ :=
    (□ ∀ p name w, ⌜bytes_safe m name w⌝ -∗ bytes p name -∗ runtime w None -∗
      run_effect runtime entry p (import_bytes m name) w (λ _ _, bytes p name))%I.

  Lemma run_null entry w :
    object_spec entry -∗ runtime w None -∗
    run entry null (λ out, ⌜out = Returned false⌝ ∗ runtime w None)%I.
  Proof.
    iIntros "#Hapi Hw".
    iPoseProof ("Hapi" $! null None w with "[] [] Hw") as "H"; [done|done|].
    iApply (run_wand with "H"). iIntros (out) "H". iDestruct "H" as (after [-> ->]) "[_ $]".
    done.
  Qed.

  Variable denotes : V -> option H -> Prop.

  Definition load_post p name w v : iProp Σ :=
    (receiver p name ∗ ∃ out after, ⌜load m name w out after⌝ ∗
      optional_owned denotes owned (encode_result id None out).1 v ∗
      runtime after (pending out))%I.

  Lemma run_load entry get p name w :
    safe m (Some name) w ->
    object_spec entry -∗ get_spec reg runtime receiver owned denotes get -∗
    receiver p name -∗ runtime w None -∗
    run entry p (λ status,
      match status with
      | Returned true => run get p (load_post p name w)
      | _ => (∀ v, ⌜denotes v None⌝ -∗ load_post p name w v)%I
      end).
  Proof.
    iIntros (Hsafe) "#Hentry #Hget Hp Hw".
    iPoseProof ("Hentry" $! p (Some name) w with "[//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (result) "H". iDestruct "H" as (mid Hstep) "[Hp Hw]".
    destruct result as [[]|e].
    - iPoseProof ("Hget" $! p name mid with "Hp Hw") as "H".
      iApply (run_wand with "H"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hget) "[Href Hw]". iExists out, after. iFrame.
      iPureIntro. by exists (Returned true), mid.
    - iIntros (v Hv). iFrame "Hp". iExists (Returned None), mid. iSplit; last by iFrame.
      iPureIntro. exists (Returned false), mid. split; first done. split; done.
    - iIntros (v Hv). iFrame "Hp". iExists (Raised e), mid. iSplit; last by iFrame.
      iPureIntro. exists (Raised e), mid. auto.
  Qed.
End Frozen.
