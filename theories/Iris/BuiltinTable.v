From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text BuiltinTable.
From SnakeEyes.Iris Require Import Contract.

Section Table.
  Context {Σ : gFunctors} {F S H : Type}.
  Variable capacity : Z.
  Variable startup : list (builtin F) -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable code : H -> F -> iProp Σ.

  (* The name pointer is retained on success. The startup resource
     carries its read share until teardown. Failure returns that share
     immediately. The initializer is registered here and invoked later. *)
  Definition append_spec (entry : binding Σ (S * H) outcome) : iProp Σ :=
    (□ ∀ p h name f t, ⌜valid_name name⌝ -∗ bytes p name -∗ □ code h f -∗ startup t -∗
      run entry (p,h) (λ out, ⌜allowed capacity t out⌝ ∗
        startup (extend t (Entry name f) out) ∗
        match out with Added => emp | NoSpace => bytes p name end))%I.

  Definition pair_post p q name f g t state : iProp Σ :=
    (⌜pair_allowed capacity t (Entry name f) state⌝ ∗
      startup (paired t (Entry name f) (Entry name g) state) ∗
      match state with
      | Neither => bytes p name ∗ bytes q name
      | FirstOnly => bytes q name
      | Both => emp
      end)%I.

  Lemma run_pair entry p q h k name f g t :
    valid_name name ->
    append_spec entry -∗ bytes p name -∗ bytes q name -∗
    □ code h f -∗ □ code k g -∗ startup t -∗
    run entry (p,h) (λ first,
      match first with
      | Added => run entry (q,k) (λ second, pair_post p q name f g t (second_result second))
      | NoSpace => pair_post p q name f g t Neither
      end).
  Proof.
    iIntros (Hname) "#Hapi Hp Hq #Hf #Hg Htable".
    iPoseProof ("Hapi" $! p h name f t with "[//] Hp Hf Htable") as "H".
    iApply (run_wand with "H"). iIntros (first) "(%Hfirst & Htable & Hrest)".
    destruct first; last by iFrame.
    iPoseProof ("Hapi" $! q k name g (t ++ [Entry name f])
      with "[//] Hq Hg Htable") as "H".
    iApply (run_wand with "H"). iIntros (second) "(%Hsecond & Htable & Hrest')".
    destruct second.
    - iEval (rewrite /extend -app_assoc /=) in "Htable". by iFrame.
    - by iFrame.
  Qed.
End Table.
