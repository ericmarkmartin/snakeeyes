From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall OptionalObject.

Section Temporary.
  Context {Σ : gFunctors} {W O E H V A X B Y : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> X -> iProp Σ.
  Variable key : B -> Y -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable first : X -> effect W O E.
  Variable second : Y -> effect W (option O) E.
  Local Notation ref := (optional_owned denotes owns).

  Definition testable := (□ ∀ h x, owns h x -∗ test h ∗ owns h x)%I.

  Lemma optional_handle obj r :
    ref obj r -∗ ⌜∃ value, denotes r value⌝ ∗ ref obj r.
  Proof.
    destruct obj as [x|].
    - iIntros "H". iDestruct "H" as (h Hr) "Hx".
      iSplit; first by iPureIntro; exists (Some h). iExists h. by iFrame.
    - iIntros "%Hr". iSplit; first by iPureIntro; exists None. done.
  Qed.

  Definition pair_post p q x y w r :=
    (input p x ∗ key q y ∗ ∃ out after,
      ⌜chain (first x) (λ obj, cleanup release obj (second y)) w out after⌝ ∗
      ref (encode_result id None out).1 r ∗ runtime after (pending out))%I.

  (* Test the first result only. An empty second result may be a
     clean miss or an error. The release observes its actual pending
     indicator, while a nonempty result retains its separate root. *)
  Theorem run_pair make invoke drop p q x y w :
    unary_spec runtime input first (owned_binding denotes owns make) -∗
    optional_spec runtime key denotes owns second invoke -∗
    release_spec runtime denotes owns release drop -∗ testable -∗
    input p x -∗ key q y -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ pair_post p q x y w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
         run invoke q (λ r, ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, pair_post p q x y w r))))%I.
  Proof.
    iIntros "#Hfirst #Hnext #Hdrop #Htest Hp Hq Hw".
    iApply (run_wand make with "(Hfirst Hp Hw)"). iIntros (v) "H".
    iDestruct "H" as ([obj|e]) "[Hr H]"; iDestruct "H" as (mid Hmake) "[Hp Hw]".
    - iDestruct "Hr" as (h Hv) "Htemp".
      iDestruct ("Htest" with "Htemp") as "[Htestable Htemp]".
      iRight. iExists h. iFrame "Htestable". iSplit; first done.
      iApply (run_wand invoke with "(Hnext Hq Hw)").
      iIntros (r) "[Hq H]". iDestruct "H" as (out seen Hnext) "[Hresult Hw]".
      iDestruct (optional_handle with "Hresult") as "[$ Hresult]".
      iPoseProof ("Hdrop" $! v (Some obj) seen (pending out) with "[Htemp] Hw") as "H".
      { iExists h. by iFrame. }
      iApply (run_wand with "H"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw".
      iFrame "Hp Hq". iExists out,after. iFrame.
      iPureIntro. exists (Returned obj),mid. split; first done. by exists seen.
    - iLeft. iFrame "Hr". iIntros (z Hz). iFrame "Hp Hq".
      iExists (Raised e),mid. iFrame. iSplit; last done.
      iPureIntro. by exists (Raised e),mid.
  Qed.
End Temporary.
