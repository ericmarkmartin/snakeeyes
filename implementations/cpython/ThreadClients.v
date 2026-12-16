From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Nullary Exception.
From SnakeEyes.Examples.Integer Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceWrappers ReleaseCode Release ReleaseCounts
  ExceptionCode Thread Indicator Raised Clear ThreadCounts.

Record indicator_symbols := {
  indicator_get_thread : loc;
  indicator_current : loc;
  indicator_type : loc;
}.

Section Restore.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.

  (* With an empty indicator Py_XDECREF receives NULL. No implementation
     or contract for Py_DECREF or object deallocation is required. *)
  Lemma wp_install_first api helper xdec dec get t w fresh v :
    fntbl_entry api (impl_PyErr_SetRaisedException helper get) -∗
    fntbl_entry helper (impl__PyErr_SetRaisedException xdec) -∗
    fntbl_entry xdec (impl_Py_XDECREF dec) -∗
    thread_get runtime get t -∗ pending_access runtime owned t -∗
    exception_reference owned fresh v -∗ runtime w None -∗
    WP Call (Val api) [Val v] {{ _, runtime w fresh }}.
  Proof.
    iIntros "Hfn Hhelper Hxdec Hget Haccess Hnew Hw".
    iApply (wp_set_on_thread with "Hfn Hget Hnew Hw"). iIntros "Hnew Hw".
    iApply (wp_replace_pending with "Hhelper Haccess Hnew Hw"). iIntros (u Hu) "Hw".
    iApply (wp_nullable_reference _ _ _ _ _ Hu with "Hxdec []"); first iApply wp_if_precond_null.
    by rewrite decide_True.
  Qed.
End Restore.

Section Inspect.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable owned : loc -> E -> iProp Σ.
  Variable tls t : loc.

  Definition indicator_entries env occurred : iProp Σ :=
    (fntbl_entry (indicator_get_thread env) (impl__PyThreadState_GET tls) ∗
     fntbl_entry (indicator_type env) impl_Py_TYPE ∗
     fntbl_entry (indicator_current env) (impl__PyErr_Occurred (indicator_type env)) ∗
     fntbl_entry occurred (impl_PyErr_Occurred (indicator_current env) (indicator_get_thread env)))%I.

  Lemma wp_thread_indicator env occurred :
    thread_access runtime tls t -∗ indicator_access runtime exception_type t -∗
    indicator_entries env occurred -∗
    thread_get runtime (indicator_get_thread env) t ∗ occurred_spec runtime exception_type occurred.
  Proof.
    iIntros "Htls Hview (#Hget & #Htype & #Hcurrent & #Hapi)".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread". iFrame "Hthread".
    iApply (wp_PyErr_Occurred with "Hapi Hcurrent Htype Hthread Hview").
  Qed.

  Lemma wp_thread_restore_and_check env client take get install set xdec dec occurred h err :
    thread_access runtime tls t -∗ indicator_access runtime exception_type t -∗
    pending_access runtime owned t -∗
    fntbl_entry client (impl_client_restore_and_check take occurred install) -∗
    indicator_entries env occurred -∗
    fntbl_entry take (impl_PyErr_GetRaisedException get (indicator_get_thread env)) -∗
    fntbl_entry get impl__PyErr_GetRaisedException -∗
    fntbl_entry install (impl_PyErr_SetRaisedException set (indicator_get_thread env)) -∗
    fntbl_entry set (impl__PyErr_SetRaisedException xdec) -∗
    fntbl_entry xdec (impl_Py_XDECREF dec) -∗ runtime h err -∗
    WP Call (Val client) [] {{ v, ⌜indicator_value exception_type h err v⌝ ∗ runtime h err }}.
  Proof.
    iIntros "Htls Hview #Haccess Hclient Hentries Htake Hget Hinstall Hset Hxdec Hw".
    iDestruct (wp_thread_indicator with "Htls Hview Hentries") as "[#Hthread #Hoccurred]".
    iPoseProof (wp_PyErr_GetRaisedException with "Htake Hget Hthread Haccess") as "#Hread".
    iApply (wp_nullary with "Hclient"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value.
    iApply (wp_wand with "(Hread Hw)"). iIntros (v) "[Href Hw]".
    iPoseProof (wp_install_first with "Hinstall Hset Hxdec Hthread Haccess Href Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hw".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "(Hoccurred Hw)"). iIntros (result) "Hresult". by iApply wps_return.
  Qed.
End Inspect.

Section Counted.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable instance : E -> Id.
  Variable tls t : loc.
  Variable rest : object_heap Id -> iProp Σ.

  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation state := (thread_rest γ ptr instance tls t rest).
  Local Notation exception_type := (exception_address ptr instance).

  Lemma wp_counted_indicator env occurred :
    indicator_entries tls env occurred -∗
    thread_get runtime (indicator_get_thread env) t ∗ occurred_spec runtime exception_type occurred.
  Proof.
    iIntros "Hentries".
    iApply (wp_thread_indicator with "[] [] Hentries").
    - iApply counted_thread_access.
    - iApply counted_indicator_access.
  Qed.

  Lemma wp_counted_restore_and_check env client take get install set xdec dec occurred h err :
    fntbl_entry client (impl_client_restore_and_check take occurred install) -∗
    indicator_entries tls env occurred -∗
    fntbl_entry take (impl_PyErr_GetRaisedException get (indicator_get_thread env)) -∗
    fntbl_entry get impl__PyErr_GetRaisedException -∗
    fntbl_entry install (impl_PyErr_SetRaisedException set (indicator_get_thread env)) -∗
    fntbl_entry set (impl__PyErr_SetRaisedException xdec) -∗
    fntbl_entry xdec (impl_Py_XDECREF dec) -∗ runtime h err -∗
    WP Call (Val client) [] {{ v, ⌜indicator_value exception_type h err v⌝ ∗ runtime h err }}.
  Proof.
    iIntros "Hclient Hentries Htake Hget Hinstall Hset Hxdec Hw".
    iApply (wp_thread_restore_and_check runtime exception_type (exception_owned γ ptr instance) tls t
      with "[] [] [] Hclient Hentries Htake Hget Hinstall Hset Hxdec Hw").
    - iApply counted_thread_access.
    - iApply counted_indicator_access.
    - iApply counted_pending_access.
  Qed.

  Variable finalize : Id -> option E -> object_heap Id -> object_heap Id -> Prop.
  Local Notation replace := (λ next e, released outside finalize (instance e) next).

  Definition clear_entries env deps api helper restore dealloc check : iProp Σ :=
    (fntbl_entry api (impl_PyErr_Clear helper (indicator_get_thread env)) ∗
     fntbl_entry helper (impl__PyErr_Clear restore) ∗
     fntbl_entry restore (restore_body deps) ∗
     fntbl_entry (restore_set deps) (impl__PyErr_SetRaisedException (restore_xdecref deps)) ∗
     fntbl_entry (restore_xdecref deps) (impl_Py_XDECREF (restore_decref deps)) ∗
     fntbl_entry (restore_decref deps) (impl_Py_DECREF dealloc check) ∗
     fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  Lemma wp_counted_clear env deps api helper restore dealloc check :
    thread_get runtime (indicator_get_thread env) t -∗
    clear_entries env deps api helper restore dealloc check -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    clear_spec runtime (replace None) api.
  Proof.
    iIntros "#Hthread (Hapi & Hhelper & Hrestore & Hset & Hxdec & Hdec & Hcheck) Hfree".
    iPoseProof (counted_release γ ptr outside state finalize _ with "Hfree") as "#Hcounts".
    iPoseProof (wp_Py_XDECREF with "Hxdec Hdec Hcheck Hcounts") as "#Hdrop".
    iPoseProof (decref_for_instances _ _ _ instance with "Hdrop") as "#Hrelease".
    iPoseProof (counted_pending_access γ ptr outside instance tls t rest) as "#Haccess".
    iPoseProof (wp__PyErr_SetRaisedException _ _ replace with "Hset Haccess Hrelease") as "#Hreplace".
    iPoseProof (wp__PyErr_Clear with "Hhelper Hrestore Hreplace") as "#Hclear".
    by iApply (wp_PyErr_Clear with "Hapi Hthread Hclear").
  Qed.

  Lemma wp_counted_clear_and_check env deps client api helper restore occurred dealloc check h err :
    fntbl_entry client (impl_client_clear_and_check api occurred) -∗
    indicator_entries tls env occurred -∗ clear_entries env deps api helper restore dealloc check -∗
    deallocate_last γ ptr outside state finalize dealloc -∗ runtime h err -∗
    WP Call (Val client) [] {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ after, ⌜clear_effect (replace None) err h after⌝ ∗ runtime after None }}.
  Proof.
    iIntros "Hclient Hentries Hclear Hfree Hw".
    iDestruct (wp_counted_indicator with "Hentries") as "[#Hthread #Hread]".
    iPoseProof (wp_counted_clear with "Hthread Hclear Hfree") as "#Hreset".
    by iApply (wp_clear_and_check with "Hclient Hreset Hread Hw").
  Qed.
End Counted.
