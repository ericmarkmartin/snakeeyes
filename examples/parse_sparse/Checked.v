From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords
  ParseUnits KeywordFinalizer KeywordFrames KeywordConsumer KeywordOmission BufferAccess BufferExports.
From SnakeEyes.Iris Require Import Contract Ownership KeywordFrames KeywordParticipant.
From SnakeEyes.CAPI Require Import Forward Stack Reference AsciiConversion ParseArgs ParseKeywords
  ParseChoice ParseTail SparsePinned BufferAccess KeywordMixed ReadRelease.
Require SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.ScalarStatus SnakeEyes.Iris.ScalarStatus.
From SnakeEyes.CAPI Require Import Status Exception OptionalObject.
From SnakeEyes.Examples.ParseSparse Require Import Code Proof Participant Saved Omission.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat)}.
  Context {B T : Type}.
  Variable γ : object_names.
  Variable η : gname.
  Variable address : nat -> loc.
  Variable base : B -> loc.
  Variable auxiliary : loc -> issued T nat B -> iProp Σ.
  Variable ticket : T -> export_view nat B -> iProp Σ.
  Variable exception_type : world -> nat -> loc.
  Local Notation live := (runtime γ η).
  Local Notation arg := (live_argument (receiver γ address)).

  Definition frame h k f ns p q prev fmt kw :=
    (arg h (Some tuple) ∗ arg k kw ∗ name f fmt ∗ keyword_names ns sparse_names ∗
      cleared_view p ∗ cell q prev)%I.

  Definition status n w (out : api_result Z nat) final (R : iProp Σ) (v : val) :=
    (⌜val_to_Z v i32 = Some (bool_code (Iris.ScalarStatus.ok out))⌝ ∗
      ParseScalars.stored i32 n final ∗ live w (pending out) ∗ R)%I.

  Lemma wp_restore client consume probe h k f ns p q n w current (out : api_result Z nat)
      (R : iProp Σ) :
    fntbl_entry client (impl_client_sparse_checked probe consume) -∗
    occurred_spec live exception_type probe -∗ test_indicator live exception_type -∗
    WP keyword_call ParseArgs.supplied consume (h,k,f,ns,tt,[p;q;n]) {{ v,
      ⌜val_to_Z v i32 = Some (encode_result id (-1) out).1⌝ ∗
      ParseScalars.stored i32 n current ∗ live w (pending out) ∗ R }} -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n])
      {{ status n w out (encode_result id current out).1 R }}.
  Proof.
    iIntros "Hfn Hprobe Htest H".
    iApply (wp_client_sparse_checked with "Hfn").
    iApply (CAPI.ScalarStatus.to_steps live exception_type consume probe n _ w current out
      (-1) _ R with "Hprobe Htest H").
    iIntros "Hn Hw HR". rewrite /status. iFrame. by destruct out.
  Qed.

  Theorem wp_checked_finalizer (m : access_model (world * Z) nat B unit T nat)
      client consume probe api release h k f ns p q old n prev fmt changed how :
    matches_body KeywordParticipant.bytes fmt ->
    fntbl_entry client (impl_client_sparse_checked probe consume) -∗
    fntbl_entry consume (impl_client_sparse_consume release api) -∗
    ordinary γ η address base auxiliary ticket api -∗
    release_api (observer m changed) (exposed γ η n) address base auxiliary
      (transfer γ ticket) release -∗
    occurred_spec live exception_type probe -∗ test_indicator live exception_type -∗
    arg h (Some tuple) -∗ arg k (Some dictionary) -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    view_space p -∗ cell q old -∗ ParseScalars.saved i32 n prev -∗ live (start how) None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n])
      {{ status n (after_call how) (KeywordConsumer.saved how) 1
          (frame h k f ns p q old fmt (Some dictionary) ∗ retired γ KeywordFinalizer.predicate)%I }}.
  Proof.
    iIntros (Hfmt) "Hfn Hconsumer Hparse Hrelease Hprobe Htest Hh Hk Hf Hns Hp Hq Hn Hw".
    have Hfinal : (encode_result id (observed changed how) (KeywordConsumer.saved how)).1 = 1.
    { by destruct how. }
    rewrite -Hfinal.
    iApply (wp_restore client consume probe h k f ns p q n (after_call how)
      (observed changed how) (KeywordConsumer.saved how) _ with "Hfn Hprobe Htest").
    iPoseProof (wp_saved γ η address base auxiliary ticket m consume api release h k f ns p q
      old n prev fmt changed how Hfmt with "Hconsumer Hparse Hrelease Hh Hk Hf Hns Hp Hq Hn Hw")
      as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hk & Hf & Hns & $ & Hp & Hq & $ & Hd & $)".
    rewrite /frame. by iFrame.
  Qed.

  Theorem wp_checked_default (m : access_model (world * Z) nat B unit T nat)
      client consume probe api release h k f ns p q prev n fmt provided w old changed :
    count_of provided w = 0%nat -> matches_body KeywordParticipant.bytes fmt ->
    fntbl_entry client (impl_client_sparse_checked probe consume) -∗
    fntbl_entry consume (impl_client_sparse_consume release api) -∗
    Omission.entry γ η address base auxiliary ticket provided api -∗
    release_api (observer m changed) (exposed γ η n) address base auxiliary
      (transfer γ ticket) release -∗
    occurred_spec live exception_type probe -∗ test_indicator live exception_type -∗
    arg h (Some tuple) -∗ arg k (keywords_of provided) -∗
    name f fmt -∗ keyword_names ns sparse_names -∗ view_space p -∗ cell q prev -∗
    ParseScalars.stored i32 n old -∗ live w None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n])
      {{ status n (note Release (issued_after w)) (Returned old) old
          (frame h k f ns p q prev fmt (keywords_of provided)) }}.
  Proof.
    iIntros (Hnone Hfmt) "Hfn Hconsumer Hparse Hrelease Hprobe Htest Hh Hk Hf Hns Hp Hq Hn Hw".
    iApply (wp_restore client consume probe h k f ns p q n (note Release (issued_after w))
      (write_back changed (issued_after w,old)).2 (Returned old) _
      with "Hfn Hprobe Htest").
    iPoseProof (wp_default γ η address base auxiliary ticket m consume api release h k f ns p q
      prev n fmt provided w old changed Hnone Hfmt
      with "Hconsumer Hparse Hrelease Hh Hk Hf Hns Hp Hq Hn Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hk & Hf & Hns & $ & Hp & Hq & $ & $)".
    rewrite /frame. by iFrame.
  Qed.
End Client.
