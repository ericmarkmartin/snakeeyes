From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Search IterSearch.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion Argument
  ObjectCall Loan ItemCalls Search Loop.
Local Open Scope Z_scope.

Section Scan.
  Context {Σ : gFunctors} {W O C E : Type}.
  Variable limit : Z.
  Variable m : search_model W O C E.
  Variable op : search_op.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable cursor : C -> iProp Σ.
  Variable valid : W -> C -> Prop.
  Local Notation state := (C * O * Z)%type.
  Local Notation result := (api_result Z E).
  Local Notation observe := (binding Σ (C * O) (api_result (option bool) E)).
  Local Notation fail := (binding Σ search_error E).
  Local Notation release := (binding Σ C unit).
  Local Notation loop := (binding Σ state result).

  (* The cursor must still support advancement when the loop goes
     round again. The runtime can establish this from a type invariant,
     from the transition or from a suitable restriction on callbacks. *)
  Definition scan_safe :=
    forall w it key n obs mid k,
      valid w it -> next_comparison m it key w (Returned obs) mid ->
      decide_search limit op n obs = Continue k -> valid mid it.

  Definition observation_spec (read : observe) : iProp Σ :=
    (□ ∀ it key w, ⌜valid w it⌝ -∗ cursor it -∗ hold key -∗ runtime w None -∗
       run_effect runtime read (it,key) (next_comparison m it key) w
         (λ _ _, cursor it ∗ hold key))%I.

  Definition reject_spec (raise : fail) : iProp Σ :=
    (□ ∀ why w, runtime w None -∗
      run raise why (λ e, ∃ after, ⌜search_failure m why w e after⌝ ∗ runtime after (Some e)))%I.

  Definition scan_input (a : state) w : iProp Σ :=
    (⌜valid w a.1.1⌝ ∗ cursor a.1.1 ∗ hold a.1.2 ∗ runtime w None)%I.
  Definition scan_output (a : state) w (out : result) : iProp Σ :=
    (∃ after, ⌜scan limit m op a.1.1 a.1.2 a.2 w out after⌝ ∗
      hold a.1.2 ∗ runtime after (pending out))%I.

  (* The continuing branch keeps the cursor. Every other branch
     consumes it, preserving any exception across that final release. *)
  Definition scan_binding (read : observe) (raise : fail) (drop : release) :
      binding Σ state (state + result).
  Proof.
    refine {| run := λ a Φ, run read a.1 (λ out, match out with
    | Raised e => run drop a.1.1 (λ _, Φ (inr (Raised e)))
    | Returned obs => match decide_search limit op a.2 obs with
      | Continue k => Φ (inl (a.1,k))
      | Answer n => run drop a.1.1 (λ _, Φ (inr (Returned n)))
      | Reject why => run raise why (λ e, run drop a.1.1 (λ _, Φ (inr (Raised e))))
      end
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([obs|e]) "H".
    - destruct (decide_search limit op a.2 obs) as [k|n|why].
      + by iApply "Hk".
      + iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
      + iApply (run_wand with "H"). iIntros (e) "H".
        iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
  Defined.

  Lemma implement_scan_step read raise drop :
    scan_safe ->
    observation_spec read -∗ reject_spec raise -∗
    drop_value_spec runtime cursor (release_cursor m) drop -∗
    loop_step (scan_binding read raise drop) scan_input scan_output.
  Proof.
    intros Hsafe. iIntros "#Hread #Hraise #Hdrop !>" ([ [it key] n] w) "(%Hvalid & Hit & Hkey & Hw)".
    iApply (run_wand read with "(Hread [//] Hit Hkey Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hread) "([Hit Hkey] & Hw)".
    destruct out as [obs|e].
    - simpl. destruct (decide_search limit op n obs) as [k|r|why] eqn:Hdecision.
      + iExists mid. iSplitL "Hit Hkey Hw".
        * rewrite /scan_input /=. iFrame. iPureIntro. eapply Hsafe; eassumption.
        * iIntros (out) "H". iDestruct "H" as (after Hscan) "[Hkey Hw]".
          iExists after. iFrame. iPureIntro. eapply ScanMore; eassumption.
      + iApply (run_wand drop with "(Hdrop Hit Hw)"). iIntros (u) "H".
        iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
        iPureIntro. eapply ScanDone; eassumption.
      + iApply (run_wand raise with "(Hraise Hw)"). iIntros (e) "H".
        iDestruct "H" as (first Hfail) "Hw".
        iApply (run_wand drop with "(Hdrop Hit Hw)"). iIntros (u) "H".
        iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
        iPureIntro. eapply ScanReject; eassumption.
    - iApply (run_wand drop with "(Hdrop Hit Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
      iPureIntro. eapply ScanError; eassumption.
  Qed.

  Local Notation acquire := (binding Σ O (api_result C E)).
  Local Notation search := (binding Σ (O * O) result).

  Definition acquisition_spec (start : acquire) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime start x (start_search m x) w (λ out mid,
        hold x ∗ success_refs (λ it, ⌜valid mid it⌝ ∗ cursor it) out))%I.

  Definition iter_binding (start : acquire) (body : loop) : search :=
    dependent_binding (λ args : O * O,
      chain_binding (reindex_binding start fst)
        (reindex_binding body (λ it, (it,args.2,0)))).

  Lemma implement_iter_search start body read raise drop :
    scan_safe -> acquisition_spec start -∗ observation_spec read -∗ reject_spec raise -∗
    drop_value_spec runtime cursor (release_cursor m) drop -∗
    unfolds_loop (scan_binding read raise drop) body -∗
    item_call_spec runtime hold hold no_loan (iter_search limit m op) (iter_binding start body).
  Proof.
    intros Hsafe. iIntros "#Hstart #Hread #Hraise #Hdrop #Hbody !>" (x key w) "Hx Hkey Hw".
    iPoseProof (implement_scan_step read raise drop Hsafe with "Hread Hraise Hdrop") as "#Hstep".
    iPoseProof (implement_loop _ _ _ _ with "Hbody Hstep") as "#Hscan".
    iApply (run_wand start with "(Hstart Hx Hw)"). iIntros (raw) "H".
    iDestruct "H" as (mid Hget) "([Hx Hit] & Hw)". destruct raw as [it|e].
    - iDestruct "Hit" as "[%Hvalid Hit]".
      iPoseProof ("Hscan" $! (it,key,0) mid with "[Hit Hkey Hw]") as "H".
      { rewrite /scan_input /=. by iFrame. }
      iApply (run_wand body with "H"). iIntros (out) "H". iDestruct "H" as (after Hscan) "[Hkey Hw]".
      iExists after. iFrame. iSplit; last by destruct out.
      iPureIntro. by exists (Returned it), mid.
    - iExists mid. iFrame. iPureIntro. by exists (Raised e), mid.
  Qed.

  Lemma implement_iter_contains (entry : search) :
    item_call_spec runtime hold hold no_loan (iter_search limit m Contains) entry -∗
    item_call_spec runtime hold hold no_loan (iter_contains limit m)
      (chain_binding entry (pure_binding (λ n, n =? 1))).
  Proof.
    iIntros "#Hentry !>" (x key w) "Hx Hkey Hw".
    iApply (run_chain with "(Hentry Hx Hkey Hw) []").
    - by iIntros (e mid _) "$".
    - iIntros (n mid _) "(Hx & Hkey & _) Hw". iApply (run_succeed with "Hw"). by iFrame.
  Qed.

  Variable installed : W -> O -> bool.
  Variable invoke : O -> O -> effect W bool E.
  Local Notation model := (with_membership m installed invoke).
  Local Notation tag := (λ x (_ : O) w, use_contains model op w x).
  Local Notation method := (binding Σ (O * O) (api_result bool E)).

  Definition search_binding read (slot : method) (fallback : search) : search :=
    item_selection read (λ use : bool, if use then
      chain_binding slot (pure_binding membership_result) else fallback).

  Lemma implement_dispatch read slot fallback :
    item_choice_spec runtime hold hold tag read -∗
    selected_item_spec runtime hold hold no_loan tag invoke true slot -∗
    item_call_spec runtime hold hold no_loan (iter_search limit m op) fallback -∗
    item_call_spec runtime hold hold no_loan (search_call limit model op)
      (search_binding read slot fallback).
  Proof.
    iIntros "#Hread #Hslot #Hfallback !>" (x key w) "Hx Hkey Hw".
    iApply (run_wand read with "(Hread Hx Hkey Hw)"). iIntros (b) "(-> & Hx & Hkey & Hw)".
    destruct (use_contains model op w x) eqn:Huse.
    - iApply (run_wand slot with "(Hslot [//] Hx Hkey Hw)"). iIntros (out) "H".
      iDestruct "H" as (mid Hcall) "((Hx & Hkey & _) & Hw)". destruct out as [b|e].
      + iExists mid. iFrame. iPureIntro. by eapply Membership.
      + iExists mid. iFrame. iPureIntro. by eapply MembershipError.
    - iApply (run_wand fallback with "(Hfallback Hx Hkey Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hcall) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. rewrite dispatch_search Huse.
      by apply (iter_with_membership limit m installed invoke).
  Qed.

  Context {H : Type}.
  Variable receive : H -> O -> iProp Σ.

  Lemma export_search resolve entry :
    loan_spec runtime receive hold resolve -∗
    item_call_spec runtime hold hold no_loan (search_call limit m op) entry -∗
    search_spec limit m runtime receive op
      (loan_binding (pair_binding resolve resolve) entry).
  Proof.
    iIntros "#Hresolve #Hentry !>" (p q x key w _) "Hp Hq Hw".
    iPoseProof (loan_pair runtime receive hold receive hold resolve resolve
      with "Hresolve Hresolve") as "#Hpair".
    iPoseProof ("Hpair" $! (p,q) (x,key) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand (pair_binding resolve resolve) with "H").
    iIntros (args) "(-> & [Hx Hkey] & Hclose & Hw)".
    iApply (run_wand entry with "(Hentry Hx Hkey Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hcall) "((Hx & Hkey & _) & Hw)".
    iExists after. iFrame. iSplit; first done. iApply "Hclose". by iFrame.
  Qed.
End Scan.
