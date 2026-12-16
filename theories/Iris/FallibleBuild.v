From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction FallibleBuild.
From SnakeEyes.Iris Require Import Contract Construction CancelBuild Reference.

Section Build.
  Context {Σ : gFunctors} {W O E H V I : Type}.
  Variable model : construction_model W O E.
  Variable reclaim : array_kind -> O -> Z -> W -> W -> Prop.
  Variable finish : O -> W -> api_result unit E -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable building : array_kind -> H -> O -> list (option O) -> iProp Σ.
  Variable kind : array_kind.
  Variable items : list O.
  Variable input : iProp Σ.
  Variable success : O -> iProp Σ.
  Local Notation n := (Z.of_nat (length items)).
  Local Notation result := (api_result unit E).

  (* The caller can supply a one-shot proof of the operation at exactly
     the builders returned by this allocation. The success path already
     owns the published result. On failure, finishing must restore a
     vacant builder and the inputs needed for unwinding. *)
  Definition finish_once w (fill : binding Σ H result) : iProp Σ :=
    (∀ p x mid, ⌜create model kind n w (Returned x) mid⌝ -∗
      building kind p x (vacant n) -∗ input -∗ runtime mid None -∗
      run fill p (λ out, ∃ last, ⌜finish x mid out last⌝ ∗ runtime last (pending_error out) ∗
        match out with
        | Returned tt => ⌜contents (arrays model) kind last x = Some items⌝ ∗
            owns p x ∗ success x
        | Raised _ => building kind p x (vacant n) ∗ input
        end))%I.

  Definition build_post w v : iProp Σ :=
    (∃ out after, ⌜fallible_build model reclaim finish kind items w out after⌝ ∗
      owned_result runtime denotes owns out after v ∗
      match out with Returned x => success x | Raised _ => input end)%I.

  Lemma run_fallible_build make fill drop i null w :
    index i n -> denotes null None ->
    create_spec model runtime index denotes test building kind make -∗
    finish_once w fill -∗ discard_vacant reclaim runtime building kind drop -∗
    input -∗ runtime w None -∗
    run make i (λ v, (⌜denotes v None⌝ ∗ build_post w v) ∨
      ∃ p, ⌜denotes v (Some p)⌝ ∗ test p ∗
        run fill p (λ out, match out with
          | Returned tt => build_post w v
          | Raised _ => run drop p (λ _, build_post w null)
          end))%I.
  Proof.
    iIntros (Hi Hnull) "#Hmake Hfill #Hdrop Hin Hw".
    iPoseProof ("Hmake" $! i n w with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "H".
    iDestruct "H" as ([x|e] mid Hcreate) "[Hcreated Hw]".
    - iDestruct "Hcreated" as (p Hv) "[Htest Hb]".
      iRight. iExists p. iFrame "Htest". iSplit; first done.
      iPoseProof ("Hfill" $! p x mid with "[//] Hb Hin Hw") as "H".
      iApply (run_wand with "H"). iIntros ([[]|e]) "H".
      + iDestruct "H" as (last Hfinish) "(Hw & %Hcontents & Howned & Hsuccess)".
        iExists (Returned x), last. iSplit.
        { iPureIntro. apply build_returned. by exists mid. }
        iFrame "Hsuccess Hw". iExists p. by iFrame.
      + iDestruct "H" as (last Hfinish) "(Hw & Hb & Hin)".
        iPoseProof ("Hdrop" $! p x n last (Some e) with "[] Hb Hw") as "H".
        { iPureIntro. apply Nat2Z.is_nonneg. }
        iApply (run_wand with "H"). iIntros (u) "(%after & %Hreclaim & Hw)".
        iExists (Raised e), after. iSplit.
        { iPureIntro. apply build_raised. right. by exists x, mid, last. }
        by iFrame.
    - iDestruct "Hcreated" as %Hv. iLeft. iSplit; first done.
      iExists (Raised e), mid. iSplit.
      { iPureIntro. apply build_raised. by left. }
      by iFrame.
  Qed.
End Build.
