From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords
  ParseUnits KeywordFinalizer KeywordFrames KeywordConsumer BufferAccess BufferExports.
From SnakeEyes.Iris Require Import Contract Ownership KeywordFrames KeywordParticipant.
From SnakeEyes.CAPI Require Import Forward Stack Reference AsciiConversion ParseArgs ParseKeywords
  ParseChoice ParseTail SparsePinned BufferAccess KeywordMixed ReadRelease.
Require SnakeEyes.CAPI.ParseScalars.
From SnakeEyes.Examples.ParseSparse Require Import Code Proof Participant.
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
  Local Notation live := (runtime γ η).

  (* The visible flag moves to the release service. That service also
     has to consume the exporter's strong reference. *)
  Definition transfer t d := (ticket t d ∗ root γ (BufferExports.exporter d))%I.
  Definition exposed n (s : world * Z) err :=
    (live s.1 err ∗ ParseScalars.stored i32 n s.2)%I.

  Lemma wp_saved_word {K} (m : access_model (world * Z) nat B K T nat)
      n p z w api (Φ : val -> iProp Σ) :
    release_api m (exposed n) address base auxiliary transfer api -∗
    exported γ address base auxiliary ticket p -∗ ParseScalars.stored i32 n z -∗ live w None -∗
    (∀ word i after, ⌜val_to_Z word i32 = Some z⌝ -∗
      ⌜provider i = KeywordFinalizer.exporter ∧ satisfies 0 (contents i)⌝ -∗
      ⌜BufferAccess.release m i None (w,z) after⌝ -∗
      cleared_view p -∗ exposed n after None -∗ Φ word) -∗
    WP (use{IntOp i32} (Val n))%E {{ word,
      (∃ x, ⌜val_to_Z word i32 = Some x⌝) ∗
      WP Call (Val api) [Val p] {{ _, Φ word }} }}.
  Proof.
    iIntros "#Hrelease Hp [%Hloc Hn] Hw Hk".
    iDestruct "Hn" as (word Hz) "Hn".
    iApply (wp_int_local _ _ _ _ _ Hloc Hz with "Hn"). iIntros "Hn".
    iSplit; first by iExists z.
    iDestruct "Hp" as (i [Hprovider Hsat]) "(Hfields & Hticket & Hroot)".
    iPoseProof ("Hrelease" $! p i (w,z) None with "[Hfields Hticket Hroot] [Hw Hn]") as "H".
    - iFrame "Hfields Hticket". rewrite -Hprovider. done.
    - rewrite /exposed /ParseScalars.stored. iFrame "Hw". iSplit; first done.
      iExists word. by iFrame.
    - iApply (wp_wand with "H"). iIntros (ignored) "[Hcleared Hafter]".
      iDestruct "Hafter" as (after Hrun) "Hstate".
      by iApply ("Hk" $! word i after with "[] [] [] Hcleared Hstate").
  Qed.

  Local Notation arg := (handle γ address).
  Definition result h k f ns p q old n fmt changed how (v : val) :=
    (arg h tuple ∗ arg k dictionary ∗ name f fmt ∗ keyword_names ns sparse_names ∗
      ⌜val_to_Z v i32 = Some (encode_result id (-1) (KeywordConsumer.saved how)).1⌝ ∗
      cleared_view p ∗ cell q old ∗ ParseScalars.stored i32 n (observed changed how) ∗
      retired γ KeywordFinalizer.predicate ∗
      live (after_call how) (pending (KeywordConsumer.saved how)))%I.

  Theorem wp_saved (m : access_model (world * Z) nat B unit T nat)
      client api release h k f ns p q old n prev fmt changed how :
    matches_body KeywordParticipant.bytes fmt ->
    fntbl_entry client (impl_client_sparse_consume release api) -∗
    ordinary γ η address base auxiliary ticket api -∗
    release_api (observer m changed) (exposed n) address base auxiliary transfer release -∗
    arg h tuple -∗ arg k dictionary -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    view_space p -∗ cell q old -∗ ParseScalars.saved i32 n prev -∗ live (start how) None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n])
      {{ result h k f ns p q old n fmt changed how }}.
  Proof.
    iIntros (Hfmt) "Hfn Hparse #Hrelease Hh Hk Hf Hns Hp Hq Hn Hw".
    iApply (wp_client_sparse_consume with "Hfn").
    iPoseProof (wp_entry γ η address base auxiliary ticket
      (λ _ : unit, flat_map (spread abi)) (λ _ _, emp%I)
      api h k f ns tt p q old n prev fmt how Hfmt
      with "Hparse Hh Hk Hf Hns [] Hp Hq Hn Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(_ & Hh & Hk & Hf & Hns & %Hv &
      Hp & Hq & Hn & #Hretired & Hw)".
    destruct how.
    { iRight. iSplit; first done.
      iApply (wp_saved_word (observer m changed) n p 1 (KeywordFinalizer.finished KeywordFinalizer.Add)
        release _ with "Hrelease Hp Hn Hw").
      iIntros (word i after Hz _ Hlast) "Hp [Hw Hn]".
      apply release_success in Hlast as ->.
      rewrite /result. iFrame "Hh Hk Hf Hns Hp Hq Hn Hw". by iSplit. }
    all: iLeft; iSplit; first done.
    all: rewrite /result; iFrame "Hh Hk Hf Hns Hp Hq Hn Hw"; by iSplit.
  Qed.
End Client.
