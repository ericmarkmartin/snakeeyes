From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory SequenceStorage Codecs Errors FormattedErrors.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
Require SnakeEyes.Iris.MessageError.
From SnakeEyes.CAPI Require Import Unary Binding Codecs Errors.
From SnakeEyes.CPython Require Import Thread ReservePool ReferenceCounts ReleaseCode Release
  CountedIdentity ListRuntime ListSetRelease ListDiagnostics DiagnosticString DiagnosticServices.

Local Open Scope Z_scope.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable em : error_format (sequence_world Id) Id loc.
  Local Notation model := (exceptions_api em).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (counted_owned γ ptr).

  Lemma list_message_alive p x w err :
    owned p x -∗ runtime w err -∗ loc_in_bounds p 0.
  Proof.
    iIntros "[-> Hroot] Hw". iDestruct "Hw" as (roots pool _) "(Hs & Hc & _)".
    iDestruct (sequence_root_live with "Hs Hroot") as %Hlive.
    by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hc") as "[$ _]".
  Qed.

  Lemma list_message_test :
    ⊢ MessageError.test_spec runtime owned wp_if_precond.
  Proof.
    iIntros "!>" (p x w) "Hmsg Hw".
    iDestruct (list_message_alive with "Hmsg Hw") as "#Hb".
    iSplitR; first by iApply wp_if_precond_alloc. by iFrame.
  Qed.

  Definition message_effects :=
    (∀ x w, on_item_release effects x w w) ∧
    (∀ x err w after, on_item_release effects x w after ->
      release_message model x err w after).

  Definition list_message_entries dec :=
    (∃ dealloc check, fntbl_entry dec (ReleaseCode.impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit ∗
      list_finalizer token γ η ptr outside resident reserve effects dealloc)%I.

  (* The count bound belongs to the post-installation world. A
     last-reference deallocator receives that world's pending indicator. *)
  Lemma list_message_release dec :
    message_effects -> list_message_entries dec -∗
    MessageError.release_spec em runtime owned (projected_binding (call_ptr dec) (λ _, tt)).
  Proof.
    iIntros ([Hsame Hcompatible]) "(%dealloc & %check & #Hd & #Hcheck & #Hfree)".
    iPoseProof (list_release_counts token γ η ptr outside resident reserve effects dealloc
      Hsame with "Hfree") as "#Hcounts".
    iIntros "!>" (p x err w) "Hmsg Hw".
    iDestruct (list_message_alive with "Hmsg Hw") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
    change (1 ≤ p.2) in Hlo. have Hnz : p.2 ≠ 0 by lia.
    iPoseProof ("Hcounts" $! p x w (Some err) with "[] Hmsg Hw") as "Hcount"; first done.
    iPoseProof (release_nonnull with "Hd Hcheck Hcount") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (after Hrelease) "Hw".
    iExists after. iFrame. by iPureIntro; apply Hcompatible.
  Qed.

  Definition list_text_helpers e t :=
    (unsized_spec (message_codec model) runtime owned (DecodeText UTF8) (str_decode e) ∗
     MessageError.set_spec em runtime receiver owned (install_text e t) ∗
     list_message_entries (str_drop e))%I.

  Lemma list_string_services e t :
    message_effects -> list_text_helpers e t -∗ string_services em runtime receiver owned e t.
  Proof.
    iIntros (Hmessage) "(Hdecode & Hset & Hdrop)".
    iFrame "Hdecode Hset". iSplit; first iApply list_message_test.
    by iApply (list_message_release with "Hdrop").
  Qed.

  Theorem wp_list_set_string e api fn get tls t :
    preserves_error_classes em -> message_effects ->
    string_entries e api fn get tls -∗ thread_access reserve tls t -∗ list_text_helpers e t -∗
    set_string_spec model runtime receiver api.
  Proof.
    iIntros (Hkeep Hrelease) "Hentries Hthread Hhelpers".
    iPoseProof (list_thread_access token γ η ptr outside resident reserve
      with "Hthread") as "Haccess".
    iPoseProof (list_string_services _ _ Hrelease with "Hhelpers") as "Hservices".
    by iApply (wp_PyErr_SetString with "Hentries Haccess Hservices").
  Qed.
End Counts.
