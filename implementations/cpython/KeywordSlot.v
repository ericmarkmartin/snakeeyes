From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls VectorCall.
From SnakeEyes.CAPI Require Import Binary Ternary Reference.
From SnakeEyes.CPython Require Import MakeTpCallFrame MakeTpCall MakeTpCallNoArgs
  BoundSlot BoundRecursion KeywordArguments.

Section Fallback.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable check : effect W unit E.
  Variable entered : iProp Σ.
  Variable mt : mt_symbols.
  Variable t : loc.

  Local Notation result := (packed_response m runtime receiver owned).

  Definition kw_not_callable p f args keywords w :=
    (⌜dispatch (calls m) w f = NotCallable⌝ ∗
      (receiver p f -∗ runtime w None -∗
       WP call_pair (mt_invalid mt) t p {{ _,
         ∃ err after, ⌜invoke (calls m) NotCallable f (Some args) keywords w (Raised err) after⌝ ∗
           receiver p f ∗ runtime after (Some err) }}))%I.

  (* The saved tp_call receives the original tuple and dictionary.
     Both refusal to enter and the nested operation must refine the
     call selected in the initial world. *)
  Definition kw_slot fn p a k f args keywords w :=
    (∃ action : effect W Id E,
      ⌜dispatch (calls m) w f = CallSlot ∧
        ∀ out after, chain check (λ _, action) w out after ->
          invoke (calls m) CallSlot f (Some args) keywords w out after⌝ ∗
      (∀ mid, ⌜check w (Returned tt) mid⌝ -∗ receiver p f -∗ receiver a args -∗
        live_argument receiver k keywords -∗ nested mid None -∗
        WP call_three (fn_loc fn) p (val_of_loc a) k {{ r,
          receiver p f ∗ receiver a args ∗ live_argument receiver k keywords ∗
          object_post nested owned (action mid) r }}))%I.

  Definition kw_slots :=
    (□ ∀ p a k f args keywords w, ⌜dispatch (calls m) w f ≠ VectorCall⌝ -∗
      ⌜tuple_args (calls m) w args⌝ -∗ ⌜optional_input (dict_args (calls m) w) keywords⌝ -∗
      receiver p f -∗ runtime w None -∗
      ∃ typ target, mt_slot p typ target ∗
        (mt_slot p typ target -∗ receiver p f ∗ runtime w None ∗
        match target with
        | None => kw_not_callable p f args keywords w
        | Some fn => kw_slot fn p a k f args keywords w
        end))%I.

  Lemma kw_guarded_slot fn p a k f args keywords w :
    kw_slot fn p a k f args keywords w -∗
    receiver p f -∗ receiver a args -∗ live_argument receiver k keywords -∗
    bc_service check runtime nested owned p a k fn w (result p a k f args keywords w).
  Proof.
    iIntros "(%action & %Hfacts & Hslot) Hp Ha Hk".
    destruct Hfacts as [Hroute Href]. iSplit.
    - iIntros (err after Herr) "Hw". iFrame "Hp Ha Hk".
      iExists (Raised err), after. iSplit.
      + iPureIntro. rewrite /apply_call Hroute. split; last done.
        apply Href. by apply chain_raised; left.
      + iFrame. iPureIntro. apply val_to_of_loc.
    - iIntros (mid Henter) "Hw".
      iApply (wp_wand with "(Hslot [] Hp Ha Hk Hw)"); first done.
      iIntros (r) "(Hp & Ha & Hk & Hpost)".
      iDestruct "Hpost" as (out after Hrun) "Hnew".
      iExists out, after. iFrame "Hnew". iIntros "Hnew". iFrame "Hp Ha Hk".
      iExists out, after. iFrame. iPureIntro. rewrite /apply_call Hroute.
      split; last by destruct out. apply Href. by exists (Returned tt), mid.
  Qed.

  Lemma kw_fallback p a k f args keywords w :
    dispatch (calls m) w f ≠ VectorCall -> tuple_args (calls m) w args ->
    optional_input (dict_args (calls m) w) keywords ->
    mt_checks check runtime nested owned entered mt t -∗ kw_slots -∗
    receiver p f -∗ receiver a args -∗ live_argument receiver k keywords -∗ runtime w None -∗
    bc_slot_access mt t p a k (result p a k f args keywords w).
  Proof.
    iIntros (Hroute Htuple Hkw) "Hchecks #Hslots Hp Ha Hk Hw".
    iDestruct ("Hslots" $! p a k f args keywords w with "[//] [//] [//] Hp Hw") as
      (typ target) "[Hslot Hclose]".
    iExists typ, target. iFrame "Hslot". iIntros "Hslot".
    iDestruct ("Hclose" with "Hslot") as "(Hp & Hw & Hrun)".
    destruct target as [fn|].
    - iApply (bc_checked with "Hchecks Hw"). by iApply (kw_guarded_slot with "Hrun Hp Ha Hk").
    - iDestruct "Hrun" as "[%Hmissing Hmissing]".
      iApply (wp_wand with "(Hmissing Hp Hw)"). iIntros (u) "Hpost".
      iDestruct "Hpost" as (err after Hraise) "[Hp Hw]". iFrame "Hp Ha Hk".
      iExists (Raised err), after. iSplit.
      + by iPureIntro; rewrite /apply_call Hmissing.
      + iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Fallback.
