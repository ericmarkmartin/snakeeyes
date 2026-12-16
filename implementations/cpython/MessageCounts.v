From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors FormattedErrors.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.MessageError.
From SnakeEyes.CAPI Require Import Unary Binding.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts CountedIdentity ReleaseCode
  Release ThreadCounts.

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
  Variable em : error_format heap Id E.
  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation state := (thread_rest γ ptr instance tls t rest).
  Local Notation owned := (counted_owned γ ptr).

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

  Definition message_compatible :=
    (∀ x err w after, released outside finalize x (Some err) w after ->
      release_message (exceptions_api em) x err w after).

  (* PyErr_SetString and _PyErr_FormatV both discard a live temporary via
     Py_DECREF after installation, with the new error already pending. *)
  Lemma counted_message_release drop dealloc check :
    message_compatible ->
    fntbl_entry drop (ReleaseCode.impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    MessageError.release_spec em runtime owned
      (projected_binding (call_ptr drop) (λ _, tt)).
  Proof.
    iIntros (Hmessage) "#Hd #Hcheck #Hfree". iIntros "!>" (p x err h) "Hmsg Hw".
    iPoseProof (counted_release_one γ ptr outside state finalize dealloc p x h (Some err)
      with "[] Hmsg Hw") as "Hcount".
    { iIntros (roots d). by iApply "Hfree". }
    iPoseProof (release_nonnull with "Hd Hcheck Hcount") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (after Hrel) "Hw".
    iExists after. iFrame. by iPureIntro; apply Hmessage.
  Qed.
End Counts.
