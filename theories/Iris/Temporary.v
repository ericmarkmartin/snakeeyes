From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall.

Section Temporary.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition object_loan : iProp Σ :=
    (□ ∀ h x, owns h x -∗ test h ∗ receiver h x ∗ (receiver h x -∗ owns h x))%I.

  Lemma result_handle (out : api_result O E) v :
    result_reference denotes owns out v -∗
    ⌜∃ value, denotes v value⌝ ∗ result_reference denotes owns out v.
  Proof.
    destruct out as [x|e].
    - iIntros "H". iDestruct "H" as (h Hv) "Hx".
      iSplit; first by iPureIntro; exists (Some h). iExists h. by iFrame.
    - iIntros "%Hv". iSplit; first by iPureIntro; exists None. done.
  Qed.

  (* An owned result becomes a temporary receiver. On failure the
     caller can return any representation of null. On success the
     continuation may reuse all input resources. Its result survives
     dropping the temporary, including when the two objects alias. *)
  Lemma run_temporary {A D : Type} (make : binding Σ A V) (invoke : binding Σ D V) drop
      (arg : H -> D) input w (resources : iProp Σ) (first : effect W O E)
      (next : O -> effect W O E) (finished : V -> iProp Σ) :
    run_effect runtime (owned_binding denotes owns make) input first w (λ _ _, resources) -∗
    release_spec runtime denotes owns release drop -∗ object_loan -∗
    (∀ h x mid, ⌜first w (Returned x) mid⌝ -∗ receiver h x -∗ resources -∗
       runtime mid None -∗
       run_effect runtime (owned_binding denotes owns invoke) (arg h) (next x) mid
         (λ _ _, receiver h x ∗ resources)) -∗
    (∀ r, resources -∗ owned_post runtime denotes owns
            (chain first (λ x, cleanup release x (next x)) w) r -∗ finished r) -∗
    run make input (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ finished z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
         run invoke (arg h) (λ r, ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, finished r))))%I.
  Proof.
    iIntros "Hcall #Hdrop #Hborrow Huse Hfinish".
    iApply (run_wand make with "Hcall"). iIntros (v) "H".
    iDestruct "H" as ([x|e]) "[Href H]"; iDestruct "H" as (mid Hrun) "[HR Hw]".
    - iDestruct "Href" as (h Hv) "Howned".
      iDestruct ("Hborrow" with "Howned") as "(Htest & Hx & Hback)".
      iRight. iExists h. iFrame "Htest". iSplit; first done.
      iPoseProof ("Huse" $! h x mid with "[//] Hx HR Hw") as "H".
      iApply (run_wand invoke with "H"). iIntros (r) "H".
      iDestruct "H" as (out) "[Href H]".
      iDestruct (result_handle with "Href") as "[$ Href]".
      iDestruct "H" as (u Ha) "[[Hx HR] Hw]".
      iDestruct ("Hback" with "Hx") as "Howned".
      iPoseProof ("Hdrop" $! v (Some x) u (pending out) with "[Howned] Hw") as "H".
      { iExists h. by iFrame. }
      iApply (run_wand with "H"). iIntros (ignored) "H".
      iDestruct "H" as (after Hdrop) "Hw". iApply ("Hfinish" with "HR").
      iExists out, after. iSplit.
      + iPureIntro. exists (Returned x), mid. split; first done. by exists u.
      + rewrite -result_reference_equiv. by iFrame.
    - iLeft. iFrame "Href". iIntros (z Hz). iApply ("Hfinish" with "HR").
      iExists (Raised e),mid. iSplit; last by iFrame. iPureIntro. exists (Raised e), mid. auto.
  Qed.
  Variable first next : O -> effect W O E.

  Definition temporary_post h x w r :=
    (receiver h x ∗ owned_post runtime denotes owns
      (chain (first x) (λ y, cleanup release y (next y)) w) r)%I.

  Lemma run_unary_temporary make use drop h x w :
    unary_spec runtime receiver first (owned_binding denotes owns make) -∗
    unary_spec runtime receiver next (owned_binding denotes owns use) -∗
    release_spec runtime denotes owns release drop -∗
    object_loan -∗ receiver h x -∗ runtime w None -∗
    run make h (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ temporary_post h x w z) ∨
      (∃ p, ⌜denotes v (Some p)⌝ ∗ test p ∗
         run use p (λ r, ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, temporary_post h x w r))))%I.
  Proof.
    iIntros "#Hmake #Huse Hdrop Hloan Hx Hw".
    iPoseProof ("Hmake" with "Hx Hw") as "Hrun".
    iApply (run_temporary make use drop id h w (receiver h x)
      (first x) next (temporary_post h x w) with "Hrun Hdrop Hloan [] []").
    - iIntros (p y mid Hfirst) "Hy Hx Hw".
      iPoseProof ("Huse" with "Hy Hw") as "Hrun".
      iApply (run_wand (owned_binding denotes owns use) with "Hrun").
      iIntros (out) "H". iDestruct "H" as (after Ha) "[Hy Hw]".
      iExists after. by iFrame.
    - iIntros (r) "Hx Hr". by iFrame.
  Qed.
End Temporary.
