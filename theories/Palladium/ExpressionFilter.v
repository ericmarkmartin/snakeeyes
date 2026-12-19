From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership RootList Size.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects
  ExpressionOwnership ExpressionBoundary GetattrService GetattrResume.

(* An already evaluated default remains in the operand ledger.
   Reuse the stack service's exception filter for one atomic call,
   including every allowed cleanup outcome after a matched failure. *)
Section Filter.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable matches : Id -> bool.
  Variable release : Id -> W -> W -> Prop.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation policy := (private_roots extra).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation support := (supports_expression γ heap policy).
  Local Notation value := (tagged_exit ObjectValue).
  Local Notation lift := (lift_value ObjectValue).
  Local Notation finish := (AttrService.finish matches release).

  Lemma expose_pending held w e :
    frame (e::held) w (Some e) -∗ core w (Some e) ∗ list_roots γ held.
  Proof.
    iIntros "[H Hrefs]". iDestruct "H" as (rs) "[Hs $]".
    iEval (rewrite list_roots_cons) in "Hrefs". iDestruct "Hrefs" as "[He $]".
    iExists _. iFrame.
  Qed.

  Lemma offer_default held d e w :
    d ∈ held -> matches e = true ->
    clear_matched matches release core -∗ frame (e::held) w (Some e) -∗
      ⌜∃ t, release e w t⌝ ∗
      ∀ t, ⌜release e w t⌝ ==∗ frame (d::held) t None.
  Proof.
    iIntros (Hd Hmatch) "#Hclear H".
    iDestruct (expose_pending with "H") as "[Hw Hrefs]".
    iDestruct ("Hclear" with "[//] Hw") as "[$ Hrelease]".
    iIntros (t Ht). iMod ("Hrelease" with "[//]") as "Ht".
    iAssert (frame held t None) with "[Ht Hrefs]" as "H".
    { rewrite expose_ledger. by iFrame. }
    iDestruct (protected_live with "H") as %[_ Hlive].
    iApply (acquire_temporaries _ _ _ [d] with "H").
    constructor; [by eapply Forall_forall|done].
  Qed.

  (* Progress of the filtered call is derived from the two resource
     contracts. Neither action must be total on arbitrary worlds. *)
  Theorem support_default held w (op : effect W Id Id) d :
    d ∈ held ->
    clear_matched matches release core -∗
    support held w (lift op) -∗
    support held w (lift (λ v r t, (∃ reply u, op v reply u ∧ finish (Some d) reply u r t)%type)).
  Proof.
    iIntros (Hd) "#Hclear Hop H". iMod ("Hop" with "H") as "[%Hex Hrun]".
    iModIntro. iApply bi.persistent_and_sep_1. iSplit.
    - destruct Hex as (out & u & Hout). apply lift_value_exact in Hout as (reply & Hop & ->).
      iApply bupd_elim.
      iMod ("Hrun" $! (value reply) u with "[]") as "H".
      { iPureIntro. apply lift_value_exact. by exists reply. }
      iModIntro. destruct reply as [y|e].
      + iPureIntro. exists (value (Returned y)),u. apply lift_value_exact.
        exists (Returned y). split; last done. by exists (Returned y),u.
      + destruct (matches e) eqn:Hmatches.
        * iDestruct (offer_default held d e u Hd Hmatches with "Hclear H") as "[%Hen _]".
          destruct Hen as [t Ht]. iPureIntro. exists (value (Returned d)),t.
          apply lift_value_exact. exists (Returned d). split; last done.
          exists (Raised e),u. by rewrite /AttrService.finish /AttrService.recover Hmatches.
        * iPureIntro. exists (value (Raised e)),u. apply lift_value_exact.
          exists (Raised e). split; last done. exists (Raised e),u.
          by rewrite /AttrService.finish /AttrService.recover Hmatches.
    - iIntros (out t Hout). apply lift_value_exact in Hout as (r & (reply & u & Hop & Hfinish) & ->).
      iMod ("Hrun" $! (value reply) u with "[]") as "H".
      { iPureIntro. apply lift_value_exact. by exists reply. }
      destruct reply as [y|e].
      + by destruct Hfinish as [-> ->].
      + rewrite /AttrService.finish /AttrService.recover in Hfinish.
        destruct (matches e) eqn:Hmatch; last by destruct Hfinish as [-> ->].
        destruct Hfinish as [-> Ht].
        iDestruct (offer_default held d e u Hd Hmatch with "Hclear H") as "[_ Hnext]".
        by iApply "Hnext".
  Qed.
End Filter.
