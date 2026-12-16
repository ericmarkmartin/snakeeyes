From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells Probe ReferenceWrappers UCS4Widen
  UnicodeAppendCode UnicodeJoinFrame UnicodeJoinGuard UnicodeEnsure.

Local Open Scope string_scope.

Record uf_symbols := UFSymbols {
  uf_type : loc; uf_message : loc; uf_exact : loc; uf_copy : loc; uf_retain : loc
}.

Definition uf_body e f :=
  impl_PyUnicode_FromObject (uc_error e) (uf_type f) (uf_message f) (uj_feature (uc_common e))
    (uf_exact f) (uj_type (uc_common e)) (uf_copy f) (uf_retain f) (uc_report e).

Section FromObject.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uf_other e f p Φ :=
    (∃ P ok, uj_member (uc_common e) p P ok ∗ P ∗
      (P -∗ if ok then WP call_ptr (uf_copy f) p {{ Φ }}
            else uc_report_type e (uf_message f) p (Φ (val_of_loc NULL_loc))))%I.

  Definition uf_request e f p Φ :=
    (∃ P exact, reads_flag P (call_pair (uf_exact f) p (uf_type f)) exact ∗ P ∗
      (P -∗ if exact then WP call_ptr (uf_retain f) p {{ Φ }}
            else uf_other e f p Φ))%I.

  (* Exact strings pass straight to _Py_NewRef. Only the remaining
     objects test the Unicode subclass flag, with distinct copy and
     diagnostic effects. *)
  Theorem wp_PyUnicode_FromObject e f p Φ :
    fntbl_entry (uc_from e) (uf_body e f) -∗ uf_request e f p Φ -∗
    WP call_ptr (uc_from e) p {{ Φ }}.
  Proof.
    iIntros "Hfn (%P & %exact & Htest & HP & Hnext)".
    iApply (wp_reference_frame _ _ "obj" _ p with "Hfn"); try done; first apply val_to_of_loc.
    iIntros (a Ha) "Ha". uj_jump. wps_bind.
    iPoseProof (read_uj_exact _ _ a with "Htest") as "#Hexact".
    iApply ("Hexact" with "[$Ha $HP]"); first done.
    iIntros (v Hv) "[Ha HP]". iSpecialize ("Hnext" with "HP").
    iApply wps_if; first exact Hv. destruct exact.
    - uj_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_cursor a p) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hnext"). iIntros (r) "Hr". iApply wps_return.
      iFrame "Hr". by iApply forget_word.
    - iDestruct "Hnext" as (S ok) "(#Hmember & HS & Hafter)".
      uj_jump. uj_jump. wps_bind. iApply ("Hmember" $! a with "[$Ha $HS]").
      iIntros (u Hu) "[Ha HS]". iSpecialize ("Hafter" with "HS").
      iApply wps_if; first exact Hu. destruct ok.
      + uj_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (read_cursor with "Ha"). iIntros "Ha".
        iApply (wp_wand with "Hafter"). iIntros (r) "Hr". iApply wps_return.
        iFrame "Hr". by iApply forget_word.
      + uj_jump. uj_jump. wps_bind.
        iPoseProof (wp_uc_report with "Ha Hafter") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (r) "[Ha Hout]".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        iApply wps_return. iFrame "Hout". by iApply forget_word.
  Qed.
End FromObject.
