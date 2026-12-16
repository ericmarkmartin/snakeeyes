From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction Capsules ObservedFill BuilderOutcome.
From SnakeEyes.Iris Require Import Contract Construction Capsules ObjectCall ObserverAccess.
Import ListNotations.
Local Open Scope Z_scope.

Section Observer.
  Context {Σ : gFunctors} {W O P E H V : Type}.
  Variable model : construction_model W O E.
  Variable caps : capsule_model W O P E.
  Variable ptr : O -> P.
  Variable cell callback : P.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable receiver : H -> option O -> iProp Σ.
  Variable loan incoming owns : H -> O -> iProp Σ.
  Variable building : array_kind -> H -> O -> list (option O) -> iProp Σ.
  Variable storage : capsule P -> iProp Σ.
  Variable writable : iProp Σ.
  Variable seen : O -> iProp Σ.
  Local Notation slot := (building TuplePayload).
  Local Notation put := (Construction.fill model TuplePayload).
  Local Notation empty := (empty_observer ptr).
  Local Notation linked := (linked_observer ptr cell).
  Local Notation armed := (armed_observer ptr cell callback).
  Local Notation action := (observed_fill model caps ptr cell callback).

  Context {I A : Type}.
  Variable index : I -> Z -> Prop.
  Variable raw : A -> option P -> Prop.
  Local Notation status := (api_result unit E).
  Local Notation receipt := (release_receipt model caps ptr cell callback runtime seen).
  Local Notation resources := (observer_resources model caps ptr cell callback runtime
    denotes test receiver incoming owns building storage writable seen).
  Local Notation post := (observed_post model caps ptr cell callback runtime loan owns
    building writable seen).

  Variable make : binding Σ (A * A * A) V.
  Variable setctx arm : binding Σ (H * A) status.
  Variable assign : binding Σ (H * I * H) status.
  Variable retain : binding Σ H V.
  Variable zero : I.
  Variable ctx fn : A.

  Definition observer_calls p q (Φ : status -> iProp Σ) v :=
    ((⌜denotes v None⌝ ∗ ∃ e, Φ (Raised e)) ∨
      ∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run setctx (h,ctx) (λ a, ⌜a = Returned tt⌝ ∗
          run assign (p,zero,h) (λ b, ⌜b = Returned tt⌝ ∗
            run arm (h,fn) (λ c, ⌜c = Returned tt⌝ ∗
              run retain q (λ u, ⌜denotes u (Some q)⌝ ∗
                run assign (p,zero,q) Φ)))))%I.

  Lemma run_observed_fill p q payload null x y w :
    index zero 0 -> raw payload (Some (ptr x)) -> raw null None ->
    raw ctx (Some cell) -> raw fn (Some callback) ->
    Capsules.create_spec caps runtime raw storage (owned_binding denotes owns make) -∗
    edit_spec caps runtime receiver raw storage ContextField setctx -∗
    edit_spec caps runtime receiver raw storage DestructorField arm -∗
    fill_spec model runtime index incoming building TuplePayload assign -∗
    retain_item_spec runtime denotes loan incoming retain -∗
    publish model runtime owns building -∗
    resources p x y -∗ slot p x [None] -∗ loan q y -∗ writable -∗ runtime w None -∗
    run make (payload,null,null) (observer_calls p q (post p q x y w)).
  Proof.
    iIntros (Hz Hpayload Hnull Hctx Hfn)
      "#Hnew #Hctx #Harm #Hfill #Hretain #Hpublish
        (Haccess & Hempty & Hlink & Hactivate) Hb Hq Hcell Hw".
    iPoseProof ("Hnew" $! payload null null (Some (ptr x)) None None w
      with "[//] [//] [//] Hempty Hw") as "H".
    iApply (run_wand make _ _ _ with "H"). iIntros (v) "H".
    iDestruct "H" as ([old|e]) "[Hobj H]"; iDestruct "H" as (allocated Hcreate) "[_ Hw]".
    - iDestruct "Hobj" as (h Hv) "Howned".
      iDestruct ("Haccess" $! v h old with "[//] Howned") as "(Ht & Harg & Hrestore)".
      iRight. iExists h. iSplit; first done. iFrame "Ht".
      have Hempty : Capsules.contents caps allocated old = Some (empty x) := proj2 Hcreate.
      iPoseProof ("Hctx" $! h ctx (Some old) (SetContext (Some cell)) allocated emp%I
        with "[//] [//] Harg [Hlink] Hw") as "H".
      { rewrite /exchange /view Hempty /=. iIntros "Hc".
        iMod ("Hlink" with "Hc") as "Hc". by iFrame. }
      iApply (run_wand with "H"). iIntros (a) "(Harg & _ & %bound & %Hcontext & Hw)".
      have Hlinked := Hcontext. rewrite /update Hempty /= in Hlinked.
      destruct Hlinked as (-> & _ & Hlinked). iSplit; first done.
      iDestruct ("Hrestore" with "Harg") as "[Hin Hslot]".
      iPoseProof ("Hfill" $! p zero h x [None] 0 old bound with "[//] Hb Hin Hw") as "H".
      iApply (run_wand with "H"). iIntros (b) "(%slots & %installed & %Hfirst & Hb & Hw)".
      destruct (fill_singleton _ _ _ _ _ _ _ _ Hfirst) as [-> [-> _]].
      iSplit; first done.
      iDestruct ("Hslot" $! bound installed with "[//] [//] Hb") as "(%Hsame & Harg & Hclose)".
      iPoseProof ("Harm" $! h fn (Some old) (SetDestructor (Some callback)) installed
        (receipt x old y) with "[//] [//] Harg [Hactivate Hcell] Hw") as "H".
      { rewrite /exchange /view Hsame /=. by iApply ("Hactivate" with "Hcell"). }
      iApply (run_wand with "H"). iIntros (c) "(Harg & Hreceipt & %active & %Harmed & Hw)".
      have Hready := Harmed. rewrite /update Hsame /= in Hready.
      destruct Hready as (-> & _ & Hready). iSplit; first done.
      iPoseProof ("Hclose" with "Harg") as "Hb".
      iApply (run_wand with "(Hretain Hq Hw)"). iIntros (u) "($ & Hq & Hin & Hw)".
      iPoseProof ("Hfill" $! p zero q x [Some old] 0 y active with "[//] Hb Hin Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "(%slots' & %after & %Hsecond & Hb & Hw)".
      destruct (fill_displaced model TuplePayload x [Some old] 0 y old _ _ _ _ eq_refl Hsecond) as [-> [-> _]].
      iDestruct ("Hreceipt" $! active after with "[//] [//] Hw") as "(%Hrelease & Hw & Hseen)".
      iDestruct ("Hpublish" $! TuplePayload p x [y] after None with "Hb Hw")
        as "(%Hcontents & Hown & Hw)".
      iExists after. iSplit.
      { iPureIntro. by eapply ObserverDelivered. }
      by iFrame.
    - iDestruct "Hobj" as %Hv. iLeft. iSplit; first done. iExists e, allocated.
      iSplit; first by iPureIntro; apply ObserverUnavailable. by iFrame.
  Qed.
End Observer.
