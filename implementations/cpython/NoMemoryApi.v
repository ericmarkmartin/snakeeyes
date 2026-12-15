From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Errors.
From SnakeEyes.CAPI Require Import Unary Binary Exception Errors.
From SnakeEyes.Examples.Errors Require Import Code Proof.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers ReleaseCode ExceptionCode
  Thread Raised NoMemoryCode NoMemoryGuard NoMemory.

Local Open Scope Z_scope.

Section Error.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : error_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.

  (* The guard only borrows the initialized class. The reserve
     operation starts and ends with a clear exception indicator. *)
  Definition memory_class_access e : iProp Σ :=
    (□ ∀ w, runtime w None -∗ ∃ p mt, initialized_class e p mt ∗
      (initialized_class e p mt -∗ runtime w None))%I.

  Definition reserve_result w (r : val) : iProp Σ :=
    (∃ p ex after,
      ⌜r = val_of_loc p ∧ raise_builtin model NoMemory w (Returned ex) after ∧
        class_of (exceptions model) after ex = builtin_class model NoMemory⌝ ∗
      loc_in_bounds p 0 ∗ owned p ex ∗ runtime after None)%I.

  Definition memory_reserve e : iProp Σ :=
    (□ ∀ w, runtime w None -∗ WP reserve_call e {{ reserve_result w }})%I.

  Definition reporter e helper xdec dec : iProp Σ :=
    (memory_entries e helper ∗
      fntbl_entry (memory_install e) (impl__PyErr_SetRaisedException xdec) ∗
      fntbl_entry xdec (impl_Py_XDECREF dec))%I.

  Definition reporter_access e t : iProp Σ :=
    (pending_access runtime owned t ∗ memory_class_access e ∗ memory_reserve e)%I.

  (* Transfer the new reference into the pending field. The old
     value is NULL, so the actual Py_XDECREF executes its empty path. *)
  Lemma install_memory e xdec dec t p ex w :
    fntbl_entry (memory_install e) (impl__PyErr_SetRaisedException xdec) -∗
    fntbl_entry xdec (impl_Py_XDECREF dec) -∗ pending_access runtime owned t -∗
    loc_in_bounds p 0 -∗ owned p ex -∗ runtime w None -∗
    WP call_pair (memory_install e) t p {{ _, runtime w (Some ex) }}.
  Proof.
    iIntros "Hset Hxdec Haccess #Hp Hown Hw".
    iAssert (exception_reference owned (Some ex) (val_of_loc p)) with "[Hown]" as "Hex".
    { iDestruct (loc_in_bounds_ptr_in_range with "Hp") as %[Hnz _].
      change (1 ≤ p.2) in Hnz. iExists p. iFrame. iPureIntro.
      split; first apply val_to_of_loc. lia. }
    iApply (wp_replace_pending with "Hset Haccess Hex Hw"). iIntros (u Hu) "Hw".
    iApply (wp_nullable_reference _ _ _ _ _ Hu with "Hxdec []"); first iApply wp_if_precond_null.
    by rewrite decide_True.
  Qed.

  Definition memory_installed w : iProp Σ :=
    (∃ ex after, ⌜raise_builtin model NoMemory w (Returned ex) after ∧
      class_of (exceptions model) after ex = builtin_class model NoMemory⌝ ∗
      runtime after (Some ex))%I.

  Lemma wp_report_memory e helper xdec dec t w :
    reporter e helper xdec dec -∗ reporter_access e t -∗ runtime w None -∗
    WP call_ptr helper t {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ memory_installed w }}.
  Proof.
    iIntros "(Hentry & Hset & Hxdec) (#Hpending & #Hclass & #Hreserve) Hw".
    iApply (wp__PyErr_NoMemory with "Hentry").
    iDestruct ("Hclass" with "Hw") as (cls mt) "[Hclass' Hrestore]".
    iExists cls, mt. iFrame "Hclass'". iIntros "Hclass'".
    iPoseProof ("Hrestore" with "Hclass'") as "Hw".
    iApply (wp_wand with "(Hreserve Hw)"). iIntros (v) "H".
    iDestruct "H" as (p ex after [-> Hraise]) "(#Hp & Hown & Hw)".
    iExists p. iSplit; first done. iFrame "Hp".
    iPoseProof (install_memory with "Hset Hxdec Hpending Hp Hown Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "Hw".
    iExists ex, after. by iFrame.
  Qed.

  Theorem wp_PyErr_NoMemory e api helper xdec dec get tls t :
    fntbl_entry api (impl_PyErr_NoMemory helper get) -∗
    fntbl_entry get (impl__PyThreadState_GET tls) -∗ thread_access runtime tls t -∗
    reporter e helper xdec dec -∗ reporter_access e t -∗ builtin_spec model runtime NoMemory api.
  Proof.
    iIntros "#Hapi #Hget #Htls #Hentry #Hreport !>" (w) "Hw".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iApply (wp_thread_forward with "Hapi Hthread Hw"). iIntros "Hw".
    iPoseProof (wp_report_memory with "Hentry Hreport Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hafter]".
    iDestruct "Hafter" as (ex after Hraise) "Hw".
    iSplit; first by iPureIntro; apply val_to_of_loc.
    iExists ex, after. iFrame. by iPureIntro; left.
  Qed.

  Theorem wp_no_memory_client e client api helper xdec dec get tls t :
    fntbl_entry client (impl_client_no_memory api) -∗
    fntbl_entry api (impl_PyErr_NoMemory helper get) -∗
    fntbl_entry get (impl__PyThreadState_GET tls) -∗ thread_access runtime tls t -∗
    reporter e helper xdec dec -∗ reporter_access e t -∗ builtin_spec model runtime NoMemory client.
  Proof.
    iIntros "Hclient Hapi Hget Htls Hentry Hreport".
    iApply (wp_builtin _ _ NoMemory with "Hclient").
    by iApply (wp_PyErr_NoMemory with "Hapi Hget Htls Hentry Hreport").
  Qed.
End Error.
