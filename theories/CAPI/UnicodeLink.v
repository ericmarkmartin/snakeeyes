From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Writer UnicodeFormat.
From SnakeEyes.Iris Require Import Contract Bind Publication BuildCall Writer WriterLink.
From SnakeEyes.CAPI Require Import Binding ObjectCall BuildInput BuildCall
  FormatArgs FormatReader UnicodeFormat.

Section Link.
  Context `{!refinedcG Σ} {W O R E : Type}.
  Variable m : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable private damaged : R -> text -> iProp Σ.
  Variable svc : services Σ R O E.
  Variable step : chunk -> R -> program Σ (api_result text E).
  Variable publish : binding Σ (api_result O E) val.

  Definition action (p : piece O) := UnicodeFormat.step m (logical p).
  Definition obligations :=
    (Writer.spec (writer m) runtime hold private damaged svc ∗
     step_rules runtime private damaged action (loan receiver unicode) erase step ∗
     publication_spec runtime hold pointer_value owned publish)%I.

  Definition route {B} (read : binding Σ (format_arg * B) (list chunk)) :=
    dispatch (λ a, invoke read a (λ ps,
      invoke (machine svc step) ps (λ out, invoke publish out finish))).

  Definition realizes {B} (read : binding Σ (format_arg * B) (list chunk))
      (call : format_arg * B -> expr) :=
    (□ ∀ a Φ, run (route read) a Φ -∗ WP call a {{ Φ }})%I.

  Lemma bind {B} (source : B -> input O -> iProp Σ) read call :
    obligations -∗ read_spec fmt source plan read -∗
    realizes read call -∗
    BuildCall.spec runtime fmt source (loans receiver unicode) (loans receiver unicode)
      (operation m) (object_binding owned call).
  Proof.
    iIntros "(Hsvc & Hstep & Hpub) Hread #Hbody".
    iPoseProof (link (writer m) runtime hold private damaged svc (@snd text (list (piece O)))
      action (loan receiver unicode) erase step pointer_value owned publish
      fmt source read with "Hread Hsvc Hstep Hpub") as "#Hcall".
    iIntros "!>" (f v x w) "Hf Hv Hp Hw".
    iPoseProof ("Hcall" $! f v x w with "Hf Hv Hp Hw") as "H".
    rewrite /operation /UnicodeFormat.format -list_fmap_compose.
    iApply ("Hbody" $! (f,v)). iExact "H".
  Qed.

  Theorem direct_entry ks entry :
    obligations -∗ realizes (direct ks) (build_call entry) -∗
    api m runtime receiver unicode owned ks entry.
  Proof.
    iIntros "H Hb".
    iApply (bind (BuildCall.physical args ks) with "H [] Hb"). iApply read_direct.
  Qed.

  Theorem cursor_entry project entry :
    obligations -∗ realizes (cursor project) (cursor_call entry) -∗
    via_list m runtime receiver unicode owned project entry.
  Proof.
    iIntros "H Hb".
    iApply (bind (BuildCall.cursor args project) with "H [] Hb"). iApply read_cursor.
  Qed.
End Link.
