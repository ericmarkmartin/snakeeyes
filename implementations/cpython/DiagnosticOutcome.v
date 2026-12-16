From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Metadata UnicodeFormat FormattedErrors.
From SnakeEyes.CAPI Require Import UnicodeFormat.
From SnakeEyes.CPython Require Import DiagnosticFormatArgs DiagnosticFormat.

Local Open Scope string_scope.

Section Outcome.
  Context {W O E : Type}.
  Variable m : model W O loc E.
  Variable em : error_format W O E.
  Variable cls : O.

  (* Only the successful rendering case passes a temporary to the
     setter. Its contents are known before installation and release. *)
  Definition diagnostic_outcome file bytes line expected w err after :=
    let render := operation m (diagnostic_input file bytes line) in
    render w (Raised err) after ∨
      ∃ msg mid, render w (Returned msg) mid ∧ string_view (strings m) mid msg expected ∧
        set_message em cls msg mid err after.

  Lemma diagnostic_result file bytes line expected w err after :
    diagnostic_content bytes line = expected ->
    diagnostic_raised file bytes line m em cls w err after <->
    diagnostic_outcome file bytes line expected w err after.
  Proof.
    intros <-. split.
    - intros (ready & Hready & Hstep). simpl in Hready. subst ready.
      destruct Hstep as [Hfail|(msg & mid & Hmake & Hset)]; first by left.
      right. exists msg, mid. split; first done. split; last done.
      by eapply diagnostic_rendered.
    - intros [Hfail|(msg & mid & Hmake & _ & Hset)]; exists w; split; try done.
      + by left.
      + right. by exists msg, mid.
  Qed.
End Outcome.
