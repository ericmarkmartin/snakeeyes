From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CallFrame.
From SnakeEyes.CAPI Require Import Reference Exception.
From SnakeEyes.CPython Require Import Indicator MethodDispatch SlotTpCallFrame
  SlotTpLookup SlotTpCall SlotTpCallModel.

Section Service.
  Context `{!refinedcG Σ} {W Slot E A : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable invoke : method_target Id -> A -> effect W Id E.
  Variable missing : Id -> effect W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target : loc -> method_target Id -> iProp Σ.
  Variable args : loc -> loc -> A -> iProp Σ.
  Variable returns : val -> Prop.
  Variable class : W -> E -> loc.
  Variable e : st_symbols.
  Variable g : required_symbols.
  Variable t : loc.
  Local Notation name := (st_name (st_runtime e)).
  Local Notation find := (find_special (method_attrs methods) call_name).
  Local Notation lookup := (method_lookup_spec methods call_name runtime receiver target
    (required_maybe g) name).
  Local Notation post := (st_outcome methods invoke missing runtime receiver owned args returns).

  Definition st_absent :=
    (□ ∀ p x w, ⌜find w x = None⌝ -∗ receiver p x -∗ runtime w None -∗
      st_report g name (∃ err after, ⌜missing x w (Raised err) after⌝ ∗
        receiver p x ∗ runtime after (Some err)))%I.

  (* At one particular call site it suffices to service those targets
     the lookup can actually produce. The obligation is linear, and is
     never used on a missing method or a failed descriptor getter. *)
  Definition st_reachable p x a k input w :=
    (∀ m plan mid, ⌜lookup_step methods call_name x w (Some (Returned plan)) mid⌝ -∗
      st_invocation invoke runtime receiver owned target args returns e t
        p x m plan a k input mid)%I.

  Definition st_hooks_with (calls : iProp Σ) :=
    (fntbl_entry (st_lookup e) (required_body g) ∗ lookup ∗
     occurred_spec runtime class (required_probe g) ∗ indicator_access runtime class t ∗
     st_absent ∗ st_target_live runtime target ∗
     calls ∗
     drop_target_spec methods runtime target (st_dec e))%I.

  Definition st_hooks := st_hooks_with
    (st_invoke_spec invoke runtime receiver owned target args returns e t).

  (* An exception in tp_descr_get preserves the updated world and
     the exact pending exception. Missing __call__ instead reports
     AttributeError using the original interned name. *)
  Lemma st_lookup_service_at p x a k input w :
    returns (val_of_loc NULL_loc) ->
    st_hooks_with (st_reachable p x a k input w) -∗
    receiver p x -∗ args a k input -∗ runtime w None -∗
    st_service e t p a k (post p x a k input w).
  Proof.
    iIntros (Hreturns) "(#Hlookup & #Hmaybe & #Hprobe & #Hindicator & #Habsent & #Hlive & Hinvoke & #Hdrop)
      Hp Ha Hw". iIntros (u) "Hu".
    iApply (wp_lookup_method with "Hlookup").
    iApply (wp_wand with "(Hmaybe Hp Hw Hu)"). iIntros (v) "H".
    iDestruct "H" as (out mid Hlookup) "(Hvalue & Hp & Hw)".
    destruct out as [[plan|err]|].
    - iDestruct "Hvalue" as (m -> Hrecord _) "[Hu Htarget]".
      iAssert (loc_in_bounds m 0) as "#Hm". { by iApply ("Hlive" with "Htarget Hw"). }
      iRight. iExists m. iSplit; first done. iSplitR; first done.
      iSpecialize ("Hinvoke" $! m plan mid with "[]"); first done.
      by iApply (st_selected_at methods invoke missing runtime receiver owned target args returns
        e t p x a k input w u m plan mid Hlookup Hrecord with
        "Hlive Hinvoke Hdrop Hu Hp Htarget Ha Hw").
    - iDestruct "Hvalue" as "[-> Hu]". iLeft. iSplit; first done.
      iApply (wp_wand with "(Hprobe Hw)"). iIntros (r) "[%Hr Hw]".
      destruct Hr as [Hr Hnz]. destruct (val_of_to_loc _ _ Hr) as [->|[-> Hnull]];
        last by rewrite Hnull in Hnz.
      iRight. iExists (class mid err). iSplit; first done.
      iAssert (loc_in_bounds (class mid err) 0) as "#Hcls".
      { by iApply (indicator_bounds with "Hindicator Hw"). }
      iSplitR; first done. iLeft. iFrame "Hu". iSplit; first done.
      iFrame "Hp Ha". iSplit; first done. iExists (Raised err),mid. iSplit.
      + iPureIntro. rewrite /lookup_step in Hlookup.
        destruct (find w x) as [d|] eqn:Hfind; last by destruct Hlookup.
        destruct Hlookup as (first & [= <-] & Hprepare).
        by eapply framed_getter_failure.
      + iFrame. by iPureIntro; apply val_to_of_loc.
    - iDestruct "Hvalue" as "[-> Hu]". iLeft. iSplit; first done.
      rewrite /lookup_step in Hlookup.
      destruct (find w x) as [d|] eqn:Hfind; first by destruct Hlookup as (? & ? & _).
      destruct Hlookup as [_ ->]. iApply (wp_wand with "(Hprobe Hw)").
      iIntros (r) "[%Hr Hw]". iLeft. iSplit; first done.
      iDestruct ("Habsent" with "[] Hp Hw") as (cls share Hlayout) "[Hcell Hset]"; first done.
      iExists cls,share. iFrame "Hcell". iSplit; first done. iIntros "Hcell".
      iApply (wp_wand with "(Hset Hcell)"). iIntros (ignored) "H".
      iDestruct "H" as (err after Hmiss) "[Hp Hw]".
      iLeft. iFrame "Hu". iSplit; first done. iFrame "Hp Ha". iSplit; first done.
      iExists (Raised err),after. iSplit; first by rewrite /framed_method Hfind.
      iFrame. by iPureIntro; apply val_to_of_loc.
  Qed.

  Lemma st_lookup_service p x a k input w :
    returns (val_of_loc NULL_loc) ->
    st_hooks -∗ receiver p x -∗ args a k input -∗ runtime w None -∗
    st_service e t p a k (post p x a k input w).
  Proof.
    iIntros (Hreturns) "(Hlookup & Hmaybe & Hprobe & Hindicator & Habsent & Hlive & #Hinvoke & Hdrop)
      Hp Ha Hw".
    iApply (st_lookup_service_at p x a k input w Hreturns with "[-Hp Ha Hw] Hp Ha Hw").
    iFrame. iIntros (m plan mid) "_". by iApply "Hinvoke".
  Qed.
End Service.
