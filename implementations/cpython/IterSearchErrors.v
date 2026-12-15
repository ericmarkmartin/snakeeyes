From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search IterSearch Errors.
From SnakeEyes.CAPI Require Import Status Errors CString.
From SnakeEyes.CPython Require Import BufferRequest IterSearchFrame IterSearchExit IterSearchDiagnose.

Section Errors.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable env : scan_symbols.

  (* Expose the exception class as a borrowed reference when calling
     PyErr_ExceptionMatches. The remaining state can depend on what
     is borrowed from the runtime. *)
  Variable view : exception_view W O E.
  Variable checking : W -> option E -> iProp Σ.

  Definition scan_match_access : iProp Σ :=
    (□ ∀ w e, runtime w (Some e) -∗ ∃ q p cls,
      ⌜has_layout_loc (sc_type_error env) void* ∧ class_valid view w cls ∧
        accepts view w (class_of view w e) [cls] = search_type_error protocol e⌝ ∗
      sc_type_error env ↦{q} val_of_loc p ∗ receiver p cls ∗ checking w (Some e) ∗
      (sc_type_error env ↦{q} val_of_loc p -∗ receiver p cls -∗
         checking w (Some e) -∗ runtime w (Some e)))%I.

  Lemma scan_matches_from_api :
    scan_match_access -∗ matches_spec checking receiver view (sc_matches env) -∗
    scan_type_matches protocol runtime env.
  Proof.
    iIntros "#Haccess #Hmatch !>" (w e) "Hw".
    iDestruct ("Haccess" with "Hw") as (q p cls (Hlayout & Hvalid & Hresult))
      "(Hcell & Hp & Hw & Hclose)".
    iExists q, p. iFrame "Hcell". iSplit; first done. iIntros "Hcell".
    iPoseProof ("Hmatch" $! p cls [cls] w e with "[] Hp Hw") as "Hcall".
    { iPureIntro. by constructor. }
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & %Hv & Hw)".
    rewrite -Hresult. iSplit; first done. by iApply ("Hclose" with "Hcell Hp Hw").
  Qed.

  (* Splitting out the literal avoids owning its bytes twice. The
     PyErr_SetString contract returns those bytes before we reconstruct
     the original runtime predicate in the post-callback world. *)
  Variable errors : error_model W O E.
  Variable reporting : search_op -> search_error -> W -> option E -> iProp Σ.
  Local Notation message op why := (cstring (scan_message env op why) (abstract_bytes (scan_message_text op why))).

  Definition scan_report_access : iProp Σ :=
    (□ ∀ op why w, runtime w None -∗ ∃ q p cls,
      ⌜has_layout_loc (scan_exception env why) void* ∧ class_valid (exceptions errors) w cls ∧
        (∀ e after, set_string errors cls (abstract_bytes (scan_message_text op why)) w e after ->
          scan_error protocol why w e after)⌝ ∗
      scan_exception env why ↦{q} val_of_loc p ∗ receiver p cls ∗ message op why ∗
      reporting op why w None ∗
      (∀ e after, scan_exception env why ↦{q} val_of_loc p -∗ receiver p cls -∗
        message op why -∗ reporting op why after (Some e) -∗ runtime after (Some e)))%I.

  Lemma scan_reports_from_api :
    scan_report_access -∗
    (□ ∀ op why, set_string_spec errors (reporting op why) receiver (sc_set_string env)) -∗
    scan_reports protocol runtime env.
  Proof.
    iIntros "#Haccess #Hset !>" (op why w) "Hw".
    iDestruct ("Haccess" $! op why w with "Hw") as (q p cls (Hlayout & Hvalid & Hresult))
      "(Hcell & Hp & Hmsg & Hw & Hclose)".
    iExists q, p. iFrame "Hcell Hmsg". iSplit; first done. iIntros "Hcell Hmsg".
    iPoseProof ("Hset" $! op why with "[] Hp Hmsg Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hmsg & Hraised)".
    iDestruct "Hraised" as (e after He) "Hw". iExists e, after.
    iSplit; first by iPureIntro; apply Hresult.
    by iApply ("Hclose" with "Hcell Hp Hmsg Hw").
  Qed.
End Errors.
