From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import UTF8ViewApi UTF8ViewFrame UTF8ViewSource UTF8ViewWarm
  UTF8ViewClients.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Section Repeat.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable p k : loc.
  Variable x : O.
  Variable w : W.
  Variable s data : text.
  Variable R : iProp Σ.
  Let tm := strings (codecs model).

  (* A restricted physical world for repeated borrows on one object.
     Closing the borrow restores the exact same metadata and byte share. *)
  Definition cached_world (w' : W) (err : option E) :=
    (⌜w' = w ∧ err = None⌝ ∗ view_kept p k data R)%I.

  Definition cached_handle (h : loc) (y : O) :=
    (⌜h = p ∧ y = x⌝ ∗ view_receiver p true)%I.

  Lemma cached_protocol e :
    payload tm w x = Some s -> utf8_cache tm w x = Some data ->
    location model UTF8View w x = Some k ->
    ⊢ view_protocol model cached_world cached_handle e.
  Proof.
    iIntros (Hs Hcache Hloc) "!>". iIntros (h y u) "[%Hpair Htype] [%Hstate Hkept]".
    destruct Hpair as [-> ->]. destruct Hstate as [-> _].
    rewrite /view_open Hs bool_decide_true; last by eexists. iFrame "Htype".
    iIntros "Htype". rewrite /view_source Hs Hcache. iExists k.
    iSplit; first done. iSplitL "Htype"; first by iFrame.
    iDestruct "Hkept" as (bytes frac Hbytes) "(Hmeta & Hbytes & Hclose)".
    iExists bytes, frac. iFrame "Hmeta Hbytes". iSplit; first done.
    iIntros "Hmeta Hbytes". iSplit; first done. iExists bytes, frac. by iFrame.
  Qed.

  Theorem wp_cached_utf8_size client api e :
    payload tm w x = Some s -> utf8_cache tm w x = Some data ->
    location model UTF8View w x = Some k ->
    fntbl_entry client (impl_client_utf8_size api) -∗ view_api_entries api e -∗
    view_receiver p true -∗ view_kept p k data R -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i64 = Some (character_count data)⌝ ∗
      view_receiver p true ∗ view_kept p k data R }}.
  Proof.
    iIntros (Hs Hcache Hloc) "Hclient Hentries Htype Hkept".
    iPoseProof (cached_protocol e Hs Hcache Hloc) as "#Hprotocol".
    iPoseProof (wp_client_utf8_size model cached_world cached_handle _ _ _ p x w
      with "Hclient Hentries Hprotocol [Htype] [Hkept]") as "Hrun"; [by iFrame|by iFrame|].
    iApply (wp_wand with "Hrun"). iIntros (v) "[[_ $] H]".
    iDestruct "H" as (out after Hview) "[%Hv [_ $]]".
    rewrite /utf8_view Hs Hcache in Hview. destruct Hview as (dest & _ & -> & _). done.
  Qed.
End Repeat.
