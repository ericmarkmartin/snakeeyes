From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dictionary Lookup ProxyLookup RequiredItem.
From SnakeEyes.Iris Require Import Contract Effects Realization Loan OperatorPhase ItemCalls FilteredLookup.

(* The getter and the direct optional API reuse one probe. A missing
   item is the only branch that calls the error constructor. *)
Section Required.
  Context {Σ : gFunctors} {O E : Type}.
  Local Notation args := (O * O)%type.
  Local Notation result := (api_result O E).
  Variable probe : binding Σ args (api_result (option O) E).
  Variable missing : binding Σ args result.

  Definition require_lookup : binding Σ args result.
  Proof.
    refine {| run := λ a Φ, run probe a (λ out,
      match out with
      | Returned (Some value) => Φ (Returned value)
      | Returned None => run missing a Φ
      | Raised e => Φ (Raised e)
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([[v|]|e]) "H"; try by iApply "Hk".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_required :
    realizable probe -> realizable missing -> realizable require_lookup.
  Proof.
    iIntros (Hprobe Hmiss a Φ) "H". iMod (Hprobe a _ with "H") as ([[v|]|e]) "H".
    - by iExists (Returned v).
    - by iApply (Hmiss a).
    - by iExists (Raised e).
  Qed.

  Variable select : binding Σ args bool.
  Variable fallback : binding Σ args result.

  Definition dispatch := item_selection select (λ b, if b then require_lookup else fallback).

  Lemma realize_dispatch :
    realizable select -> realizable probe -> realizable missing -> realizable fallback ->
    realizable dispatch.
  Proof.
    iIntros (Hselect Hprobe Hmiss Hfallback a Φ) "H".
    iMod (Hselect a _ with "H") as ([]) "H".
    - by iApply (realize_required Hprobe Hmiss a).
    - by iApply (Hfallback a).
  Qed.

  Context {W : Type}.
  Variable tables : dict_model W O E.
  Variable miss : O -> O -> W -> E -> W -> Prop.
  Variable exact : W -> O -> bool.
  Variable other : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable left right hold : O -> iProp Σ.
  Local Notation tag := (λ x (_ : O) w, exact w x).
  Local Notation inner := (items tables miss exact other).
  Local Notation borrow := (pair_loan left right).

  Definition probe_spec := selected_item_spec runtime left right (accepted_ref hold) tag
    (lookup_value tables) true probe.

  Lemma implement_required :
    probe_spec -∗ item_call_spec runtime left right hold (λ x k, reject (miss x k)) missing -∗
    selected_item_spec runtime left right hold tag (required tables miss) true require_lookup.
  Proof.
    iIntros "#Hprobe #Hmiss !>" (x k w Hx) "Hx Hk Hw".
    iApply (run_wand probe with "(Hprobe [//] Hx Hk Hw)").
    iIntros (out) "H". iDestruct "H" as (mid Hstep) "((Hx & Hk & Hv) & Hw)".
    destruct out as [[v|]|e].
    - iExists mid. iFrame. iPureIntro. exists (Returned (Some v)), mid. done.
    - iApply (run_wand missing with "(Hmiss Hx Hk Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hfail) "H".
      iExists after. iFrame. iPureIntro. by exists (Returned None), mid.
    - iExists mid. iFrame. iPureIntro. exists (Raised e), mid. done.
  Qed.

  Lemma implement_dispatch :
    item_choice_spec runtime left right tag select -∗
    probe_spec -∗ item_call_spec runtime left right hold (λ x k, reject (miss x k)) missing -∗
    item_call_spec runtime left right hold (get other Item) fallback -∗
    item_call_spec runtime left right hold (get inner Item) dispatch.
  Proof.
    iIntros "#Hselect #Hprobe #Hmiss #Hother".
    iApply (implement_selection runtime left right hold tag
      (λ b, if b then required tables miss else get other Item) select
      (λ b, if b then require_lookup else fallback) with "Hselect []").
    iIntros "!>" ([]).
    - by iApply (implement_required with "Hprobe Hmiss").
    - by iApply (selected_item with "Hother").
  Qed.

  Variable unicode : W -> O -> Prop.
  Variable target : W -> O -> option O.
  Local Notation model := (forwarded target inner).

  Definition direct w x := match target w x with Some _ => false | None => exact w x end.

  Lemma implement_route :
    item_choice_spec runtime left right (λ x _ w, direct w x) select -∗
    lookup_route_spec model Item runtime unicode borrow select.
  Proof.
    iIntros "#Hread !>" (x k w _) "[Hx Hk] Hw".
    iApply (run_wand select with "(Hread Hx Hk Hw)"). iIntros (b) "(-> & Hx & Hk & Hw)".
    iFrame. iPureIntro. rewrite /direct /=. by destruct (target w x), (exact w x).
  Qed.

  Lemma implement_direct :
    probe_spec -∗ direct_lookup_spec model Item runtime unicode borrow hold probe.
  Proof.
    iIntros "#Hprobe !>" (x k w action _ Hroute) "[Hx Hk] Hw".
    simpl in Hroute. destruct (target w x); first discriminate.
    destruct (exact w x) eqn:Hx; last discriminate. injection Hroute as <-.
    iApply (run_effect_wand with "(Hprobe [//] Hx Hk Hw)").
    iIntros (out after _) "(Hx & Hk & Ho)". by iFrame.
  Qed.
End Required.
