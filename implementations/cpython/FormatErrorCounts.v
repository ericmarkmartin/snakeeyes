From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.MessageError.
From SnakeEyes.CAPI Require Import Unary UnicodeFormat FormatAlerts.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts CountedIdentity ReleaseCode Release
  ExceptionCode Thread Raised Clear ThreadCounts FormatErrorFrame FormatError FormatErrorApi.
From SnakeEyes.Examples.FormatAlerts Require Import Code.
Require SnakeEyes.CAPI.VaList.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable instance : E -> Id.
  Variable tls t : loc.
  Variable rest : heap -> iProp Σ.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable em : error_format heap Id E.
  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation state := (thread_rest γ ptr instance tls t rest).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation replace := (λ next e, released outside finalize (instance e) next).

  (* Obtain the comparison permission from the live object at the
     time of the test. The address alone does not establish liveness. *)
  Lemma counted_test :
    ⊢ MessageError.test_spec runtime owned wp_if_precond.
  Proof.
    iIntros "!>" (p x h) "[-> Hroot] Hw".
    iAssert (loc_in_bounds (ptr x) 0) as "#Hb".
    { iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
      iDestruct (root_live with "Hstore Hroot") as %Hlive.
      by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]". }
    iSplitR; first by iApply wp_if_precond_alloc. by iFrame.
  Qed.

  Definition housekeeping e deps restore dealloc check :=
    (fntbl_entry (format_clear e) (impl__PyErr_Clear restore) ∗
     fntbl_entry restore (restore_body deps) ∗
     fntbl_entry (restore_set deps) (impl__PyErr_SetRaisedException (restore_xdecref deps)) ∗
     fntbl_entry (restore_xdecref deps) (ReleaseCode.impl_Py_XDECREF (format_decref e)) ∗
     fntbl_entry (format_decref e) (ReleaseCode.impl_Py_DECREF dealloc check) ∗
     fntbl_entry check impl_snakeeyes_immortal_bit ∗
     deallocate_last γ ptr outside state finalize dealloc)%I.

  (* The same decrement code is used in both phases. A finalizer
     runs with a clear indicator for the old error and a pending
     exception for the temporary message. *)
  Definition compatible :=
    (∀ old w after, replace None old w after -> clear em old w after) ∧
    (∀ x err w after, released outside finalize x (Some err) w after ->
      release_message (exceptions_api em) x err w after).

  Lemma counted_services e deps restore dealloc check :
    compatible ->
    housekeeping e deps restore dealloc check -∗
    MessageError.set_spec em runtime (present receiver) owned (set_message e t) -∗
    services runtime receiver owned em e t.
  Proof.
    iIntros ([Hclear Hmessage]) "(#Hreset & #Hrestore & #Hset & #Hx & #Hd & #Hcheck & #Hfree) #Hinstall".
    iPoseProof (counted_release γ ptr outside state finalize dealloc with "Hfree") as "#Hcounts".
    iPoseProof (wp_Py_XDECREF with "Hx Hd Hcheck Hcounts") as "#Hxdec".
    iPoseProof (decref_for_instances _ _ _ instance with "Hxdec") as "#Hrelease".
    iPoseProof (counted_pending_access γ ptr outside instance tls t rest) as "#Haccess".
    iPoseProof (wp__PyErr_SetRaisedException _ _ replace with "Hset Haccess Hrelease") as "#Hreplace".
    iPoseProof (wp__PyErr_Clear with "Hreset Hrestore Hreplace") as "#Hclear".
    iSplit.
    - iIntros "!>" (h saved) "Hw". iApply (wp_wand with "(Hclear Hw)").
      iIntros (v) "H". iDestruct "H" as (after Hstep) "Hw".
      iExists after. iFrame. iPureIntro. destruct saved; [by apply Hclear|done].
    - iSplit; first iApply counted_test. iSplit; first done.
      iIntros "!>" (p x err h) "Hmsg Hw".
      iPoseProof (counted_release_one γ ptr outside state finalize dealloc p x h (Some err)
        with "[] Hmsg Hw") as "Hcount".
      { iIntros (roots d). by iApply "Hfree". }
      iPoseProof (release_nonnull with "Hd Hcheck Hcount") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "H".
      iDestruct "H" as (after Hrel) "Hw".
      iExists after. iFrame. by iPureIntro; apply Hmessage.
  Qed.

  Variable m : model heap Id loc E.
  Variable unicode : loc -> Id -> iProp Σ.
  Variable project : VaList.projection Σ.

  Theorem wp_counted_format e deps restore dealloc check client api fn get :
    compatible ->
    fntbl_entry client (impl_client_list api) -∗ entries e api fn get tls -∗
    housekeeping e deps restore dealloc check -∗
    MessageError.set_spec em runtime (present receiver) owned (set_message e t) -∗
    via_list m runtime receiver unicode owned project (format_make e) -∗
    cursor_api m runtime receiver unicode em project client.
  Proof.
    iIntros (Hok) "Hclient Hentries Hhouse Hset Hmake".
    iPoseProof (counted_services _ _ _ _ _ Hok with "Hhouse Hset") as "Hservices".
    iPoseProof (counted_thread_access γ ptr outside instance tls t rest) as "Htls".
    by iApply (wp_format_client with "Hclient Hentries Htls Hservices Hmake").
  Qed.
End Counts.
