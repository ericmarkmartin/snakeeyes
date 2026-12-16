From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text FormatSyntax FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Contract Raise.
Require SnakeEyes.Iris.MessageError.
From SnakeEyes.CAPI Require Import Reference CString Raise BuildInput BuildCall FormatArgs
  UnicodeFormat FormatAlerts MessageLink.
From SnakeEyes.CPython Require Import CursorScope DiagnosticCall DiagnosticInternal
  DiagnosticFormatArgs FormatErrorFrame FormatError FormatErrorApi.
Require SnakeEyes.CAPI.VaList.

Section Site.
  Context `{!refinedcG Σ}.
  Variable d : diagnostic_env.
  Variable project : VaList.projection Σ.
  Variable file : loc.
  Variable bytes : text.
  Variable line : Z.

  Local Notation format := ((diag_format d, 1%Qp) : format_arg).
  Let fixed_worker fn : loc -> expr :=
    (λ p, invoke_error fn (diag_thread d) (diag_system d,format,p)).

  (* The adapter's variadic frame is external. Its worker receives
     exactly one narrow string pointer and one signed int. *)
  Definition file_line_scope fn :=
    (□ ⌜line ∈ i32⌝ -∗ cursor_scope project (file_line file line) (fixed_worker fn)
      (diagnostic_format (diag_adapter d) (diag_thread d) (diag_system d)
        (diag_format d) file (i2v line i32)))%I.

  Context {W O E : Type}.
  Variable m : model W O loc E.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Variable cls : O.

  Definition diagnostic_assets :=
    (present receiver (diag_system d) cls ∗
     cstring (diag_format d) diagnostic_template ∗ storage Narrow (file,bytes))%I.

  Local Notation data := (diagnostic_input (O:=O) file bytes line).
  Local Notation arguments := (BuildCall.cursor args project).

  Lemma diagnostic_assets_equiv :
    diagnostic_assets ⊣⊢
    present receiver (diag_system d) cls ∗ fmt format data ∗ loans receiver unicode data.
  Proof.
    have Hloans : loans receiver unicode data ⊣⊢ storage Narrow (file,bytes).
    { change ((storage Narrow (file,bytes) ∗ emp ∗ emp ∗ emp ∗ emp)%I ⊣⊢ storage Narrow (file,bytes)).
      by rewrite !right_id. }
    rewrite Hloans /diagnostic_assets /fmt.
    have Hparse := diagnostic_parses (O:=O) file bytes line.
    iSplit.
    - iIntros "[$ [Hfmt $]]". by iSplit.
    - iIntros "[$ [[_ Hfmt] $]]". done.
  Qed.

  Definition diagnostic_raised :=
    raise_message em cls (operation m data) None.

  Theorem wp_diagnostic_worker e fn w :
    fntbl_entry fn (error_body e) -∗ services runtime receiver owned em e (diag_thread d) -∗
    via_list m runtime receiver unicode owned project (format_make e) -∗
    diagnostic_assets -∗ runtime w None -∗
    scoped_worker project (file_line file line) (fixed_worker fn)
      (diagnostic_assets ∗ pending_post runtime (raise_message em cls (operation m data)) None w).
  Proof.
    iIntros "Hfn Hservices Hmake Hassets Hw".
    iPoseProof (wp__PyErr_FormatV e fn (diag_thread d) with "Hfn") as "Hsteps".
    iPoseProof (link_error m runtime receiver unicode owned em (reset e (diag_thread d))
      (set_message e (diag_thread d)) (FormatError.drop e) arguments
      (cursor_call (format_make e)) (invoke_error fn (diag_thread d))
      with "Hservices Hmake Hsteps") as "#Hbody".
    iDestruct (diagnostic_assets_equiv with "Hassets") as "(Hcls & Hfmt & Hloan)".
    iIntros (p) "Hcursor".
    iPoseProof ("Hbody" $! (diag_system d) format p cls data None w
      with "Hcls [Hfmt Hcursor Hloan] Hw") as "Hrun".
    { iSplitL "Hfmt"; first done. iSplitL "Hcursor"; last done.
      by rewrite /BuildCall.cursor diagnostic_arguments. }
    iApply (wp_wand with "Hrun"). iIntros (v) "H".
    iDestruct "H" as (u) "(_ & Hcls & (Hfmt & Hcursor & Hloan) & Hpending)".
    iEval (rewrite /BuildCall.cursor diagnostic_arguments) in "Hcursor".
    iSplitL "Hcursor"; first done. iSplitR "Hpending"; last done.
    iApply diagnostic_assets_equiv. iSplitL "Hcls"; first done. by iSplitL "Hfmt".
  Qed.

  Variable outer : W -> option E -> iProp Σ.
  Variable step : W -> E -> W -> Prop.

  Definition diagnostic_window :=
    (□ ∀ w, outer w None -∗ diagnostic_assets ∗ runtime w None ∗
      (∀ after err, diagnostic_assets -∗ runtime after (Some err) -∗ outer after (Some err)))%I.

  Theorem wp_file_line_install e fn :
    line ∈ i32 ->
    (∀ w err after, diagnostic_raised w err after -> step w err after) ->
    file_line_scope fn -∗ diagnostic_window -∗
    fntbl_entry fn (error_body e) -∗ services runtime receiver owned em e (diag_thread d) -∗
    via_list m runtime receiver unicode owned project (format_make e) -∗
    diagnostic_install outer d file line step.
  Proof.
    iIntros (Hline Hstep) "#Hscope #Haccess #Hfn #Hservices #Hmake".
    iIntros "!>" (w) "Hw".
    iDestruct ("Haccess" with "Hw") as "(Hassets & Hw & Hclose)".
    iPoseProof (wp_diagnostic_worker e fn w with "Hfn Hservices Hmake Hassets Hw") as "Hrun".
    iPoseProof ("Hscope" with "[]") as "Hcall"; first done.
    iApply (wp_scoped_result with "Hcall Hrun").
    iIntros "[Hassets H]". iDestruct "H" as (err after Hraise) "Hw".
    iExists err, after. iSplit; first by iPureIntro; apply Hstep.
    by iApply ("Hclose" with "Hassets Hw").
  Qed.
End Site.
