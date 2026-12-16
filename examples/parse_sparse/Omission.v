From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords
  ParseUnits KeywordFinalizer KeywordFrames KeywordConsumer KeywordOmission BufferAccess BufferExports.
From SnakeEyes.Iris Require Import Contract Ownership KeywordFrames KeywordParticipant KeywordOmission.
From SnakeEyes.CAPI Require Import Forward Stack Reference AsciiConversion ParseArgs ParseKeywords
  ParseChoice ParseTail SparsePinned BufferAccess KeywordMixed ReadRelease.
Require SnakeEyes.CAPI.ParseScalars.
From SnakeEyes.Examples.ParseSparse Require Import Code Proof Participant Saved.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Omitted.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat)}.
  Context {B T : Type}.
  Variable γ : object_names.
  Variable η : gname.
  Variable address : nat -> loc.
  Variable base : B -> loc.
  Variable auxiliary : loc -> issued T nat B -> iProp Σ.
  Variable ticket : T -> export_view nat B -> iProp Σ.

  Local Notation live := (runtime γ η).
  Local Notation arg := (live_argument (receiver γ address)).
  Local Notation parser := (KeywordEvaluate.units KeywordFinalizer.model).
  Local Notation slots := (storage γ address base auxiliary ticket).
  Definition entry provided :=
    mixed_direct abi (KeywordOmission.view provided) parser operations allowed live
      (receiver γ address) slots (kinds false).

  Lemma supplied_ordinary api :
    entry true api ⊣⊢ ordinary γ η address base auxiliary ticket api.
  Proof. done. Qed.

  Definition result h k f ns p q prev n fmt provided w old changed (v : val) :=
    let last := write_back changed (issued_after w,old) in
    (arg h (Some tuple) ∗ arg k (keywords_of provided) ∗
      name f fmt ∗ keyword_names ns sparse_names ∗ ⌜val_to_Z v i32 = Some old⌝ ∗
      cleared_view p ∗ cell q prev ∗ ParseScalars.stored i32 n last.2 ∗ live last.1 None)%I.

  (* Success without a predicate leaves the integer untouched. The client
     needs a known initial value even though the parser may skip it. *)
  Theorem wp_default (m : access_model (world * Z) nat B unit T nat)
      client api release h k f ns p q prev n fmt provided w old changed :
    count_of provided w = 0%nat -> matches_body KeywordParticipant.bytes fmt ->
    fntbl_entry client (impl_client_sparse_consume release api) -∗ entry provided api -∗
    release_api (observer m changed) (exposed γ η n) address base auxiliary
      (transfer γ ticket) release -∗
    arg h (Some tuple) -∗ arg k (keywords_of provided) -∗
    name f fmt -∗ keyword_names ns sparse_names -∗ view_space p -∗ cell q prev -∗
    ParseScalars.stored i32 n old -∗ live w None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n])
      {{ result h k f ns p q prev n fmt provided w old changed }}.
  Proof.
    iIntros (Hnone Hfmt) "Hfn Hparse #Hrelease Hh Hk Hf Hns Hp Hq [%Hn Hword] Hw".
    iDestruct "Hword" as (word Hz) "Hword".
    iApply (wp_client_sparse_consume with "Hfn").
    iPoseProof (wp_mixed abi (KeywordOmission.view provided) parser operations allowed live
      (receiver γ address) slots (λ _ : unit, flat_map (spread abi)) (λ _ _, emp%I)
      (kinds false) api h k f ns tt (destinations p None q prev n word)
      specification w Runtime.SparsePinned.limits fmt sparse_names tuple (keywords_of provided)
      [KeywordFinalizer.exporter] 0 (only_profile _ _ _ w fmt provided Hnone Hfmt) eq_refl
      with "Hparse Hh Hk Hf Hns [] [Hp Hq Hword] Hw") as "H"; first done.
    { iFrame. iPureIntro. split; first done. exact (val_to_Z_length _ _ _ Hz). }
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hk & Hf & Hns & _ & H)".
    iDestruct "H" as (out after [Hv Hrun]) "[Hslots Hw]".
    apply (none_exact w) in Hrun as [-> ->].
    iDestruct "Hslots" as "(Hp & Hq & [_ Hword] & _)".
    iRight. iSplit; first done.
    iApply (wp_saved_word γ η address base auxiliary ticket (observer m changed)
      n p old (issued_after w) release _ with "Hrelease Hp [Hword] Hw").
    - rewrite /ParseScalars.stored. iSplit; first done. iExists word. by iFrame.
    - iIntros (copy i last Hcopy _ Hlast) "Hp [Hw Hword]".
      apply released in Hlast as ->. rewrite /result. by iFrame.
  Qed.
End Omitted.
