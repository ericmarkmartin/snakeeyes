From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Thread DiagnosticCode DiagnosticCall.

Local Open Scope Z_scope.

Record diagnostic_env := DiagnosticEnv {
  diag_tls : loc; diag_thread : loc; diag_get : loc;
  diag_cell : loc; diag_system : loc; diag_format : loc; diag_adapter : loc
}.

Section Report.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable d : diagnostic_env.
  Local Notation symbol := (error_symbol (diag_cell d) (diag_system d)).
  Local Notation format :=
    (diagnostic_format (diag_adapter d) (diag_thread d) (diag_system d) (diag_format d)).

  Definition diagnostic_entries api :=
    (fntbl_entry api (impl__PyErr_BadInternalCall (diag_cell d) (diag_format d)
       (diag_get d) (diag_adapter d)) ∗
     fntbl_entry (diag_get d) (impl__PyThreadState_GET (diag_tls d)))%I.

  Definition diagnostic_access :=
    (thread_access runtime (diag_tls d) (diag_thread d) ∗
     □ ∀ w, runtime w None -∗ symbol ∗ (symbol -∗ runtime w None))%I.

  (* This contract is only for the fixed adapter used at the selected
     source site. It sees the state after any preceding finalizer. *)
  Definition diagnostic_install file (line : Z) (step : W -> E -> W -> Prop) :=
    (□ ∀ w, runtime w None -∗ WP format file (i2v line i32)
       {{ _, ∃ err after, ⌜step w err after⌝ ∗ runtime after (Some err) }})%I.

  Theorem wp_internal_report api file line step w :
    val_to_Z (i2v line i32) i32 = Some line ->
    diagnostic_entries api -∗ diagnostic_access -∗
    diagnostic_install file line step -∗ runtime w None -∗
    WP internal_error api file (i2v line i32)
      {{ _, ∃ err after, ⌜step w err after⌝ ∗ runtime after (Some err) }}.
  Proof.
    iIntros (Hline) "[Hapi Hget] [Htls #Hsymbol] #Hinstall Hw".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iApply (wp__PyErr_BadInternalCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hline
      with "Hapi Hthread Hw").
    iIntros "Hw". iDestruct ("Hsymbol" with "Hw") as "[Hsymbol' Hclose]".
    iFrame "Hsymbol'". iIntros "Hsymbol'". by iApply ("Hinstall" with "(Hclose Hsymbol')").
  Qed.
End Report.
