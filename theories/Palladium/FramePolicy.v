From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionOwnership ExpressionBoundary.

Section Frame.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Implicit Types (policy : root_policy Σ W Id) (act : effect W (datum Id) Id).

  (* Hold an extra resource across an operation. Reassembly can use
     the actual outcome, including writes on the raising path. The
     operation need not leave the private root ledger unchanged. *)
  Lemma support_policy policy (larger : root_policy Σ W Id) held w act :
    (∀ rs, larger w None rs -∗ policy w None rs ∗
      ∀ out after rs', ⌜act w out after⌝ -∗
        policy after (pending out) rs' -∗ larger after (pending out) rs') -∗
    supports_expression γ heap policy held w act -∗
    supports_expression γ heap larger held w act.
  Proof.
    iIntros "Hsplit Hop [H Hheld]". iDestruct "H" as (rs) "[Hs Hextra]".
    iDestruct ("Hsplit" with "Hextra") as "[Hp Hclose]".
    iMod ("Hop" with "[Hs Hp Hheld]") as "[$ Hall]".
    { iFrame "Hheld". iExists rs. by iFrame. }
    iModIntro. iIntros (out after Hrun).
    iMod ("Hall" with "[//]") as "[H Hrefs]". iDestruct "H" as (rs') "[Hs Hp]".
    iModIntro. iFrame "Hrefs". iExists rs'. iFrame "Hs".
    by iApply ("Hclose" with "[//] Hp").
  Qed.

  Corollary support_private_frame (extra : W -> option Id -> iProp Σ) (R : iProp Σ)
      held w act :
    supports_expression γ heap (private_roots extra) held w act -∗
    supports_expression γ heap (private_roots (λ v e, extra v e ∗ R)%I) held w act.
  Proof.
    iApply support_policy. iIntros (rs) "[$ HR]". by iIntros (out after rs' Hrun) "$".
  Qed.
End Frame.
