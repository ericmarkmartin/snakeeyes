From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects PathConversion PathDispatch.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Loan RootedOperation
  OperatorPhase LengthConversion Consumption RootedTest ObjectCall Publication Realization RealizeEffects.
Require SnakeEyes.Iris.PathConversion.

(* Returning a path always transfers a new root. This is separate
   from the loan of the input, even for a string returned unchanged. *)
Record path_services (Σ : gFunctors) (O E : Type) := Services {
  retain : binding Σ O (api_result O E);
  lookup : binding Σ O (api_result (option O) E);
  call : binding Σ O (api_result O E);
  drop : binding Σ O unit;
  complain : binding Σ problem (api_result O E)
}.
Arguments Services {Σ O E} _ _ _ _ _.
Arguments retain {Σ O E} _.
Arguments lookup {Σ O E} _.
Arguments call {Σ O E} _.
Arguments drop {Σ O E} _.
Arguments complain {Σ O E} _.

Section Resolver.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable s : path_services Σ O E.
  Local Notation operation := (rooted_operation runtime hold).
  Local Notation consumer := (consuming runtime hold hold).
  Local Notation refs := (success_refs hold).
  Local Notation result := (api_result O E).

  Definition complaints :=
    (□ ∀ why old w, runtime w old -∗
      run_effect runtime (complain s) why (reject m why old) w (λ _ _, emp))%I.
  Definition drops := drop_value_spec runtime hold (release m) (drop s).
  Definition services :=
    (□ (operation succeed (retain s) ∗
      loan_operation runtime hold (accepted_ref hold) (special m) (lookup s) ∗
      operation (invoke m) (call s) ∗ drops ∗ complaints))%I.

  (* A temporary of the wrong type stays rooted until the diagnostic
     has run. The release then observes the pending exception. *)
  Definition reject_entry why :=
    cleanup_binding (reindex_binding (complain s) (λ _ : O, why)) (drop s).
  Definition check_entry test why :=
    branch (inspect runtime test) (pure_binding id) (reject_entry why).
  Definition call_entry := chain_binding (cleanup_binding (call s) (drop s))
    (check_entry (supported m) InvalidResult).

  Definition dispatch_entry : binding Σ O result.
  Proof.
    refine {| run := λ x Φ, run (lookup s) x (λ found,
      match found with
      | Returned (Some f) => run call_entry f Φ
      | _ => run (complain s) MissingMethod Φ
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([[f|]|e]) "H"; by iApply (run_wand with "H Hk").
  Defined.
  Definition resolve_entry := branch (inspect runtime (supported m)) (retain s) dispatch_entry.

  Lemma reject_ok why : complaints -∗ drops -∗
    consumer (reject_and_release m why) (reject_entry why).
  Proof.
    iIntros "#Hreport #Hdrop !>" (x w) "Hx Hw".
    iPoseProof ("Hreport" $! why None w with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (mid (e & -> & Hfailed)) "[_ Hw]".
    iApply (run_wand with "(Hdrop Hx Hw)"). iIntros (_) "H".
    iDestruct "H" as (last Hd) "Hw". iExists last. iFrame.
    iPureIntro. by exists e,mid.
  Qed.

  Lemma check_ok test why : complaints -∗ drops -∗
    consumer (check_value m test why) (check_entry test why).
  Proof.
    iIntros "#Hreport #Hdrop !>" (x w) "Hx Hw".
    iApply (run_branch runtime hold test _ _ _ x w _ with "[] Hx Hw"); first iApply inspect_ok.
    iIntros "Hx Hw". rewrite /check_value. destruct (test w x).
    - iExists w. by iFrame.
    - by iApply (reject_ok with "Hreport Hdrop Hx Hw").
  Qed.

  Lemma call_ok : services -∗ consumer (checked_call m) call_entry.
  Proof.
    iIntros "#(_ & _ & Hcall & Hdrop & Hreport)".
    iApply (sequence_consumers runtime hold hold hold _ _
      (λ f, cleanup (release m) f (invoke m f)) (check_value m (supported m) InvalidResult)
      with "[] []").
    - by iApply (consume_release with "Hcall Hdrop").
    - by iApply (check_ok with "Hreport Hdrop").
  Qed.

  Lemma report_missing x old w :
    complaints -∗ hold x -∗ runtime w old -∗
    run_effect runtime (complain s) MissingMethod (reject m MissingMethod old) w
      (λ out _, hold x ∗ refs out).
  Proof.
    iIntros "#Hreport Hx Hw". iApply (run_effect_wand with "(Hreport Hw)").
    iIntros (out after (e & -> & _)) "_". by iFrame.
  Qed.

  Lemma dispatch_ok : services -∗ operation (dispatch m) dispatch_entry.
  Proof.
    iIntros "#Hservices". iPoseProof (call_ok with "Hservices") as "#Hcall".
    iDestruct "Hservices" as "#(_ & Hfind & _ & _ & Hreport)".
    iIntros "!>" (x w) "Hx Hw".
    iApply (run_wand with "(Hfind Hx Hw)"). iIntros (found) "H".
    iDestruct "H" as (mid Hfind) "([Hx Hfound] & Hw)".
    destruct found as [[f|]|e].
    - iApply (run_wand with "(Hcall Hfound Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hcall) "[Hout Hw]". iExists after. iFrame.
      iPureIntro. by exists (Returned (Some f)),mid.
    - iPoseProof (report_missing x _ _ with "Hreport Hx Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hmiss) "[Hout Hw]". iExists after. iFrame.
      iPureIntro. by exists (Returned None),mid.
    - iPoseProof (report_missing x _ _ with "Hreport Hx Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hmiss) "[Hout Hw]". iExists after. iFrame.
      iPureIntro. by exists (Raised e),mid.
  Qed.

  Theorem implement_resolve : services -∗ operation (resolve m) resolve_entry.
  Proof.
    iIntros "#Hs". iPoseProof (dispatch_ok with "Hs") as "#Hdispatch".
    iDestruct "Hs" as "#[Hnew _]".
    iPoseProof (choose_operation runtime hold hold (supported m) succeed (dispatch m)
      (inspect runtime (supported m)) (retain s) dispatch_entry
      with "[] Hnew Hdispatch") as "#Hchoose"; first iApply inspect_ok.
    iIntros "!>" (x w) "Hx Hw". iApply (run_wand with "(Hchoose Hx Hw)").
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hout Hw]".
    iExists after. iFrame. by iPureIntro; apply dispatch_exact.
  Qed.

  Theorem publish_resolve {H K V} (receive : H -> O -> iProp Σ)
      (decode : binding Σ H O) denotes (own : K -> O -> iProp Σ)
      (publish : binding Σ result V) :
    loan_spec runtime receive hold decode -∗
    publication_spec runtime hold denotes own publish -∗ services -∗
    Iris.PathConversion.path_spec m runtime receive
      (owned_binding denotes own (loan_binding decode (publish_binding resolve_entry publish))).
  Proof.
    iIntros "Hloan Hpub Hs".
    iApply (publish_loan with "Hloan Hpub"). by iApply implement_resolve.
  Qed.

  Definition available := realizable (retain s) /\ realizable (lookup s) /\
    realizable (call s) /\ realizable (drop s) /\ realizable (complain s).

  Lemma realize_check test why :
    realizable (drop s) -> realizable (complain s) -> realizable (check_entry test why).
  Proof.
    intros Hd Hc. apply realize_branch; [apply realize_inspect|apply realize_pure|].
    apply realize_cleanup; [by apply realize_reindex|done].
  Qed.

  Theorem realize_resolve : available -> realizable resolve_entry.
  Proof.
    intros (Hretain & Hlookup & Hcall & Hdrop & Hreport).
    apply realize_branch; [apply realize_inspect|done|].
    have Hmethod : realizable call_entry.
    { apply realize_chain; [by apply realize_cleanup|by apply realize_check]. }
    iIntros (x Φ) "H". iMod (Hlookup x _ with "H") as ([[f|]|e]) "H".
    - by iApply Hmethod.
    - by iApply Hreport.
    - by iApply Hreport.
  Qed.
End Resolver.
