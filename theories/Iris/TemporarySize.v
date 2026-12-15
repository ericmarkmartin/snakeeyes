From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length ContainerSize TemporarySize.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Temporary ContainerSize Realization.

Section Measure.
  Context {Σ : gFunctors} {W O E I A H V : Type} {maximum : Z}.
  Variable view : container_view W O maximum.
  Variable kind : container_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : A -> I -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable first : I -> effect W O E.

  Definition measured_post := unary_post runtime argument
    (λ input, temporary_size view kind release (first input)).

  (* A failed constructor has no live handle to release. Success
     borrows the owned result for one infallible size read. The input
     resource is returned independently, including in an aliasing call. *)
  Lemma run_measured make read drop p input w :
    sized view kind (first input) w ->
    unary_spec runtime argument first (owned_binding denotes owns make) -∗
    container_size_spec view runtime receiver kind read -∗
    release_spec runtime denotes owns release drop -∗
    object_loan receiver owns test -∗ argument p input -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∃ e, measured_post p input w (Raised e)) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run read h (λ n, run drop v (λ _, measured_post p input w (Returned n)))))%I.
  Proof.
    iIntros (Hready) "#Hmake #Hread #Hdrop #Hborrow Hp Hw".
    iPoseProof ("Hmake" with "Hp Hw") as "H".
    iApply (run_wand make with "H"). iIntros (v) "H".
    iDestruct "H" as ([x|e]) "[Href H]"; iDestruct "H" as (mid Hstep) "[Hp Hw]".
    - iDestruct "Href" as (h Hv) "Howned".
      iDestruct ("Hborrow" with "Howned") as "(Htest & Hx & Hback)".
      iRight. iExists h. iFrame "Htest". iSplit; first done.
      destruct (Hready x mid Hstep) as (n & Hview).
      iPoseProof ("Hread" $! h x mid n with "[//] Hx Hw") as "H".
      iApply (run_wand with "H"). iIntros (r) "(-> & Hx & Hw)".
      iDestruct ("Hback" with "Hx") as "Howned".
      iPoseProof ("Hdrop" $! v (Some x) mid None with "[Howned] Hw") as "H".
      { iExists h. by iFrame. }
      iApply (run_wand with "H"). iIntros (_) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
      iPureIntro. exists (Returned x),mid. split; first done.
      exists mid. split; last done. by exists n.
    - iLeft. iFrame "Href". iExists e,mid. iFrame. iPureIntro.
      exists (Raised e),mid. by split.
  Qed.

  (* For a language-neutral implementation execute just the calls
     selected by the branch, preserving the measured result across
     the final release. *)
  Lemma perform_measured make read drop p input w :
    sized view kind (first input) w ->
    realizable make -> realizable read -> realizable drop ->
    unary_spec runtime argument first (owned_binding denotes owns make) -∗
    container_size_spec view runtime receiver kind read -∗
    release_spec runtime denotes owns release drop -∗
    object_loan receiver owns test -∗ argument p input -∗ runtime w None ==∗
    ∃ out, measured_post p input w out.
  Proof.
    iIntros (Hready Hmake Hread Hdrop) "Hmake Hread Hdrop Hloan Hp Hw".
    iPoseProof (run_measured make read drop p input w Hready
      with "Hmake Hread Hdrop Hloan Hp Hw") as "H".
    iMod (Hmake p _ with "H") as (v) "[[_ H]|H]".
    - iDestruct "H" as (e) "H". by iExists (Raised e).
    - iDestruct "H" as (h _) "[_ H]".
      iMod (Hread h _ with "H") as (n) "H".
      iMod (Hdrop v _ with "H") as (_) "H". by iExists (Returned n).
  Qed.
End Measure.
