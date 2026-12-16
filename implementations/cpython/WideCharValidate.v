From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import UCS4Api WideCharFrame WideCharCall WideCharCheck WideCharError
  WideCharRow.

Local Open Scope string_scope.

Section Validate.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* Classifying a receiver takes only a type loan. A data loan is
     conditional on membership in the Unicode family. *)
  Definition wc_classes :=
    (□ ∀ h x w, ⌜h.2 ≠ 0⌝ -∗ receiver h x -∗ runtime w None -∗
      let status := Some (present (payload (strings model) w x)) in
      wc_status h status ∗ (wc_status h status -∗ receiver h x ∗ runtime w None))%I.

  Definition wc_rows e links :=
    (□ ∀ h x w s, ⌜payload (strings model) w x = Some s⌝ -∗
      receiver h x -∗ runtime w None -∗ ∃ path width,
        wc_row e links h path width s ∗
        (wc_row e links h path width s -∗ receiver h x ∗ runtime w None))%I.

  Definition wa_errors e alloc :=
    (ucs_failure model runtime BadArgument (wa_error e alloc true) ∗
     ucs_failure model runtime ExpectedText (wa_error e alloc false))%I.

  Definition wa_validated e f alloc h p cap obj w (Φ : val -> iProp Σ) :=
    let failure why :=
      (∀ err after, ⌜fail model why w err after⌝ -∗ runtime after (Some err) -∗
        Φ (wa_sentinel alloc))%I in
    (live_argument receiver h obj -∗
      match obj with
      | None => failure BadArgument
      | Some x =>
          match payload (strings model) w x with
          | None => failure ExpectedText
          | Some _ => runtime w None -∗ wa_args f alloc h p cap -∗
              WPs Goto "#2" {{ wa_blocks e f alloc, wa_post f alloc Φ }}
          end
      end)%I.

  Lemma wps_wa_validate e f alloc h p cap obj w Φ :
    wa_checks e -∗ wc_classes -∗ wa_errors e alloc -∗
    wa_args f alloc h p cap -∗ live_argument receiver h obj -∗ runtime w None -∗
    wa_validated e f alloc h p cap obj w Φ -∗
    WPs Goto "#0" {{ wa_blocks e f alloc, wa_post f alloc Φ }}.
  Proof.
    iIntros "#Hcheck #Hclasses [#Hmissing #Hwrong] Hargs Hh Hw Hnext".
    destruct obj as [x|]; last first.
    { iApply (wps_wa_check _ _ _ None with "Hcheck Hh Hargs"). iIntros "Hh Hargs".
      iApply (wps_wa_error _ _ _ true with "Hargs").
      iApply (wp_wand with "(Hmissing Hw)"). iIntros (v) "(%err & %after & %Hfail & Hw)".
      by iApply ("Hnext" with "Hh [//] Hw"). }
    iDestruct "Hh" as "[%Hnz Hh]".
    iDestruct ("Hclasses" with "[//] Hh Hw") as "[Hstatus Hrestore]".
    iApply (wps_wa_check with "Hcheck Hstatus Hargs"). iIntros "Hstatus Hargs".
    iDestruct ("Hrestore" with "Hstatus") as "[Hh Hw]".
    iSpecialize ("Hnext" with "[$Hh]"); first done.
    destruct (payload (strings model) w x) as [s|].
    - by iApply ("Hnext" with "Hw Hargs").
    - iApply (wps_wa_error _ _ _ false with "Hargs").
      iApply (wp_wand with "(Hwrong Hw)"). iIntros (v) "(%err & %after & %Hfail & Hw)".
      by iApply ("Hnext" with "[//] Hw").
  Qed.
End Validate.
