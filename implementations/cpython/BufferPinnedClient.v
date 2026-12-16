From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BufferExports BufferAccess.
From SnakeEyes.Iris Require Import BufferAccess.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import BufferOwner.
From SnakeEyes.Examples.BufferAccess Require Import Proof.

Section Pinned.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable x : O.

  (* A pinned receiver protects the released object only if the export
     comes from that receiver. A forwarding wrapper must prove this too. *)
  Lemma pin_simple_get api :
    (∀ h w i after, acquire m x 0 w (Returned i) after ->
      receiver h x -∗ runtime after None -∗ ⌜provider i = x⌝) ->
    simple_get_api m runtime receiver address start auxiliary ticket api -∗
    simple_get_api m runtime (pinned_reference receiver x) address start auxiliary
      (pinned_ticket ticket x) api.
  Proof.
    iIntros (Hprovider). iIntros "#Hget !>" (h p y w) "[-> Hh] Hp Hw".
    iApply (wp_wand with "(Hget Hh Hp Hw)"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (out Hv) "[Hh Hpost]".
    iDestruct "Hpost" as (after Hacquire) "[Hw Hview]".
    iExists out. iSplit; first done. destruct out as [i|err].
    - iDestruct (Hprovider h w i after Hacquire with "Hh Hw") as %Hx.
      iDestruct "Hview" as "[Hfields Hticket]".
      iSplitL "Hh"; first by iFrame. iExists after. by iFrame.
    - iSplitL "Hh"; first by iFrame. iExists after. by iFrame.
  Qed.
End Pinned.
