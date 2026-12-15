From iris.base_logic.lib Require Import invariants.
From iris.proofmode Require Import proofmode.

(* Publish a fraction of immutable storage for an unbounded number of
   readers. A reader takes a fresh share out of the invariant, so its
   access need not be an atomic load. Reclamation is outside this rule. *)
Section StaticStorage.
  Context `{!invGS Σ}.
  Variable N : namespace.
  Variable storage : Qp -> iProp Σ.

  Definition pinned := inv N (∃ q, storage q)%I.

  Lemma pin_storage q :
    storage q ={⊤}=∗ pinned.
  Proof.
    iIntros "H". iApply inv_alloc. iNext. iExists q. done.
  Qed.

  Hypothesis divide : ∀ q, storage q -∗ storage (q/2)%Qp ∗ storage (q/2)%Qp.

  Lemma read_pinned :
    pinned ={⊤}=∗ ∃ q, ▷ storage q.
  Proof.
    iIntros "#H". rewrite /pinned. iInv "H" as (q) "Hq" "Hclose".
    iPoseProof (divide q) as "Hsplit".
    iAssert (▷ (storage (q/2)%Qp ∗ storage (q/2)%Qp))%I with "[Hq Hsplit]" as "[H1 H2]".
    { iNext. by iApply "Hsplit". }
    iMod ("Hclose" with "[H1]") as "_"; first by iNext; iExists _.
    iModIntro. iExists _. done.
  Qed.
End StaticStorage.
