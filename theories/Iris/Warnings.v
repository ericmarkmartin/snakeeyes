From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Warnings.
From SnakeEyes.Iris Require Import Contract Effects Reference.
Local Open Scope Z_scope.

Section Warnings.
  Context {Σ : gFunctors} {W O E H N V R : Type}.
  Variable model : warning_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable string : N -> text -> iProp Σ.
  Variable optional_string : N -> option text -> iProp Σ.
  Variable integer ssize : V -> Z -> Prop.
  Local Notation status := (api_result unit E).

  Definition warn_spec (api : binding Σ (H * N * V) status) : iProp Σ :=
    (□ ∀ c p v category msg level w,
      ⌜ssize v level ∧ 0 < level ∧ admissible model w category⌝ -∗
      live c category -∗ string p msg -∗ runtime w None -∗
      run_effect runtime api (c,p,v) (warn model category msg level) w
        (λ _ _, live c category ∗ string p msg))%I.

  Definition explicit_spec (api : binding Σ (H * N * N * V * N * H) status) : iProp Σ :=
    (□ ∀ c p f v m r category msg file line modname registry w,
      ⌜integer v line ∧ admissible model w category⌝ -∗
      live c category -∗ string p msg -∗ string f file -∗ optional_string m modname -∗
      live r registry -∗ runtime w None -∗
      run_effect runtime api (c,p,f,v,m,r)
        (explicit model category msg file line modname registry) w
        (λ _ _, live c category ∗ string p msg ∗ string f file ∗
           optional_string m modname ∗ live r registry))%I.

  Variable reference : option E -> R -> iProp Σ.

  (* Take the indicator after a default RuntimeWarning. A successful
     outcome covers both suppression and display. *)
  Definition captured p msg w v : iProp Σ :=
    (string p msg ∗ ∃ out after, ⌜warn model None msg 1 w out after⌝ ∗
       reference (pending out) v ∗ runtime after None)%I.

  Lemma run_capture api take null p one msg w :
    ssize one 1 ->
    warn_spec api -∗ take_spec runtime reference take -∗
    live null None -∗ string p msg -∗ runtime w None -∗
    run api (null,p,one) (λ _, run take tt (captured p msg w)).
  Proof.
    iIntros (Hone) "#Hapi #Htake Hnull Hp Hw".
    iPoseProof ("Hapi" $! null p one None msg 1 w with "[] Hnull Hp Hw") as "Hcall".
    { iPureIntro. split; [assumption|]. split; [lia|done]. }
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[_ Hp] Hw]".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[Href Hw]".
    iFrame "Hp". iExists out, after. by iFrame.
  Qed.
End Warnings.
