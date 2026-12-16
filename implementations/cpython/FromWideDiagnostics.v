From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text FormattedErrors UnicodeFormat WideText.
From SnakeEyes.Iris Require Import Contract Raise.
From SnakeEyes.CAPI Require Import Reference CString Raise BuildInput BuildCall FormatArgs
  UnicodeFormat FormatAlerts.
From SnakeEyes.CPython Require Import Thread CursorScope DiagnosticCall DiagnosticInternal
  FormatErrorFrame FormatErrorApi FromWideWord FromWideScanFrame FromWideScanBranch
  FromWideRequests FromWideFormat.
Require SnakeEyes.CAPI.VaList.

Local Open Scope Z_scope.

Section Internal.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable wide : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.

  Lemma fw_link_internal e d :
    diagnostic_entries d (fw_bad e) -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d (fw_file e) 2012 (fail wide BadArgument) -∗
    fw_internal wide runtime e.
  Proof.
    iIntros "#Hbad #Haccess #Hinstall !>" (w) "Hw".
    by iApply (wp_internal_report _ _ _ _ 2012 with "Hbad Haccess Hinstall Hw").
  Qed.
End Internal.

Section Range.
  Context `{!refinedcG Σ}.
  Variable e : from_wide_env.
  Variable project : VaList.projection Σ.
  Variable h : loc.
  Local Notation format := ((fw_format e, 1%Qp) : format_arg).
  Let worker api : loc -> expr := λ p, list_call api (h,format,p).

  (* The external variadic bridge evaluates its two arguments with
     the checked unsigned projection, invokes PyErr_FormatV, then ends
     the borrowed cursor. No result or exception is assumed here. *)
  Definition fw_range_scope api :=
    (□ ∀ c v, ⌜c ∈ i32 ∧ val_to_Z v u32 = Some (as_word c)⌝ -∗
      cursor_scope project (fw_format_args c) (worker api) (fw_diagnostic e h v))%I.

  Context {W O E : Type}.
  Variable m : model W O loc E.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Variable cls : O.
  Let data := fw_format_input (O:=O).

  Definition fw_assets := (present receiver h cls ∗ cstring (fw_format e) fw_template)%I.
  Definition fw_raised c := raise_message em cls (operation m (data c)) None.

  Lemma fw_assets_equiv c :
    fw_assets ⊣⊢ present receiver h cls ∗ fmt format (data c) ∗ loans receiver unicode (data c).
  Proof.
    have Hloan : loans receiver unicode (data c) ⊣⊢ emp.
    { change ((emp ∗ emp ∗ emp ∗ emp ∗ emp ∗ emp)%I ⊣⊢ (emp : iProp Σ)). by rewrite !right_id. }
    rewrite Hloan right_id /fw_assets /fmt. have Hparse := fw_parses (O:=O) c.
    iSplit.
    - iIntros "[$ Hfmt]". by iSplit.
    - by iIntros "[$ [_ $]]".
  Qed.

  Lemma wp_fw_worker api c w :
    cursor_api m runtime receiver unicode em project api -∗ fw_assets -∗ runtime w None -∗
    scoped_worker project (fw_format_args c) (worker api)
      (fw_assets ∗ pending_post runtime (raise_message em cls (operation m (data c))) None w).
  Proof.
    iIntros "#Hbody Hassets Hw".
    iDestruct (fw_assets_equiv c with "Hassets") as "(Hcls & Hfmt & Hloan)".
    iIntros (p) "Hcursor".
    iPoseProof ("Hbody" $! h format p cls (data c) None w
      with "Hcls [Hfmt Hcursor Hloan] Hw") as "Hrun".
    { iSplitL "Hfmt"; first done. iSplitL "Hcursor"; last done.
      by rewrite /BuildCall.cursor fw_arguments. }
    iApply (wp_wand with "Hrun"). iIntros (v) "H".
    iDestruct "H" as (u) "(_ & Hcls & (Hfmt & Hcursor & Hloan) & Hpending)".
    iEval (rewrite /BuildCall.cursor fw_arguments) in "Hcursor".
    iSplitL "Hcursor"; first done. iSplitR "Hpending"; last done.
    iApply (fw_assets_equiv c). iSplitL "Hcls"; first done. by iSplitL "Hfmt".
  Qed.

  Variable wide : wide_model W O E.
  Variable outer : W -> option E -> iProp Σ.

  Definition fw_window :=
    (□ ∀ w, outer w None -∗ error_symbol (fw_value e) h ∗ fw_assets ∗ runtime w None ∗
      (∀ after err, error_symbol (fw_value e) h -∗ fw_assets -∗
        runtime after (Some err) -∗ outer after (Some err)))%I.

  Theorem fw_link_range f api fn get tls t :
    (∀ c w err after, c ∈ i32 -> ¬codepoint c -> fw_raised c w err after ->
      fail wide InvalidRange w err after) ->
    fw_range_scope api -∗ fw_window -∗
    entries f api fn get tls -∗ thread_access runtime tls t -∗
    services runtime receiver owned em f t -∗
    via_list m runtime receiver unicode owned project (format_make f) -∗
    fw_outside wide outer e.
  Proof.
    iIntros (Hstep) "#Hscope #Hwindow Hentries Htls Hservices Hmake".
    iPoseProof (wp_PyErr_FormatV m runtime receiver unicode owned em project
      f api fn get tls t with "Hentries Htls Hservices Hmake") as "#Hapi".
    iIntros "!>" (c w [Hc Hbad]) "Hw".
    iDestruct ("Hwindow" with "Hw") as "(Hcell & Hassets & Hw & Hclose)".
    iExists h. iFrame "Hcell". iIntros "Hcell" (v Hv).
    iPoseProof (wp_fw_worker api c w with "Hapi Hassets Hw") as "Hrun".
    iPoseProof ("Hscope" $! c v with "[]") as "Hcall"; first done.
    iApply (wp_scoped_result with "Hcall Hrun"). iIntros "[Hassets H]".
    iDestruct "H" as (err after Hraise) "Hw". iExists err, after.
    iSplit; first by iPureIntro; eapply Hstep.
    by iApply ("Hclose" with "Hcell Hassets Hw").
  Qed.
End Range.
