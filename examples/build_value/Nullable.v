From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects SequenceStorage BuilderProfile
  BuildValue BuildFormat ObjectBuild BuildNull.
From SnakeEyes.Iris Require Import Ownership ObjectReserve.
From SnakeEyes.CAPI Require Import Binary Reference CString BuildValue BuildFormat HandleTable BuildNull.
From SnakeEyes.Examples.BuildValue Require Import Code Proof.
Require SnakeEyes.CAPI.VaList.

Section Client.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Variable tab : table Id.
  Local Notation runtime := (ObjectReserve.state policy γ η ρ empty none system).
  Local Notation profile := (model policy empty none system).
  Local Notation hold := (root γ).
  Local Notation owns := (at_pointer tab hold).
  Local Notation ptr := (address tab).
  Local Notation service := (one policy γ η ρ empty none system tab).
  Local Notation err := (pending_or_system system).

  Lemma wp_dispatch client api :
    fntbl_entry client (impl_client_one api) -∗ service api -∗
    objects profile runtime owns owns 1%nat client ∗ null_object profile runtime owns client.
  Proof.
    iIntros "#Hfn Hlink".
    iDestruct (both_direct policy γ η ρ empty none system tab api with "Hlink") as "[Ho Hn]".
    iSplitL "Ho".
    - by iApply (wp_spelled profile runtime owns owns Single with "Hfn Ho").
    - by iApply (wp_one_null_spelled with "Hfn Hn").
  Qed.

  (* A live handle to Python None can be borrowed and returned with
     a second root, even by the same entry that handles null below. *)
  Theorem wp_none client api (p : loc * Qp) s w :
    accepts Automatic [Retain] s ->
    fntbl_entry client (impl_client_one api) -∗ service api -∗
    cstring_fraction p.1 p.2 s -∗ hold none -∗ runtime w None -∗
    WP call_pair client p.1 (ptr none) {{ v,
      ⌜val_to_loc v = Some (ptr none)⌝ ∗ cstring_fraction p.1 p.2 s ∗
      hold none ∗ hold none ∗ runtime w None }}.
  Proof.
    iIntros (Hs) "Hfn Hlink Hf Hx Hw".
    iDestruct (both_direct policy γ η ρ empty none system tab api with "Hlink") as "[Ho _]".
    iPoseProof (wp_lend profile runtime owns owns client api p (ptr none) none w s Hs
      with "Hfn Ho Hf [Hx] Hw") as "H"; first by rewrite live_pointer.
    iApply (wp_wand with "H"). iIntros (v) "(Hv & Hf & Hx & Hw)".
    iDestruct "Hv" as (q [Hv _]) "[-> Hy]". iEval (rewrite live_pointer) in "Hx". by iFrame.
  Qed.

  Theorem wp_null client api (p : loc * Qp) s mode w saved :
    accepts Automatic [mode] s ->
    fntbl_entry client (impl_client_one api) -∗ service api -∗
    cstring_fraction p.1 p.2 s -∗ runtime w saved -∗
    WP call_pair client p.1 NULL_loc {{ v,
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ cstring_fraction p.1 p.2 s ∗
      runtime w (Some (err saved)) }}.
  Proof.
    iIntros (Hs) "Hfn Hlink Hf Hw".
    iDestruct (wp_dispatch with "Hfn Hlink") as "[_ H]".
    iPoseProof ("H" $! s p [NULL_loc] mode w saved with "[Hf] [] Hw") as "H";
      [by iFrame|done|].
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out) "[Hv H]".
    iDestruct "H" as (after Hstep) "[[[_ Hf] _] Hw]".
    apply (null_exact policy empty none system saved w) in Hstep as [-> ->]. by iFrame.
  Qed.

  Variable project : VaList.projection Σ.
  Local Notation body := (copied policy γ η ρ empty none system tab project).

  Lemma wp_cursor_null fn (p : loc * Qp) v s mode w saved :
    accepts Automatic [mode] s ->
    null_copy profile runtime owns project fn -∗
    cstring_fraction p.1 p.2 s -∗ cursor project v [NULL_loc] -∗ runtime w saved -∗
    WP vcall fn (p,v) {{ r,
      ⌜val_to_loc r = Some NULL_loc⌝ ∗ cstring_fraction p.1 p.2 s ∗
      cursor project v [NULL_loc] ∗ runtime w (Some (err saved)) }}.
  Proof.
    iIntros (Hs) "Hapi Hf Hv Hw".
    iPoseProof ("Hapi" $! s p v mode w saved with "[Hf] Hv Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (r) "H". iDestruct "H" as (out) "[Hr H]".
    iDestruct "H" as (after Hstep) "[[[_ Hf] Hv] Hw]".
    apply (null_exact policy empty none system saved w) in Hstep as [-> ->]. by iFrame.
  Qed.

  (* Reuse the same cursor immediately after failure. The second call
     observes the pending exception and leaves its identity unchanged. *)
  Theorem wp_twice client api (p : loc * Qp) v s mode w saved :
    accepts Automatic [mode] s ->
    fntbl_entry client (impl_client_vbuild api) -∗ body api -∗
    cstring_fraction p.1 p.2 s -∗ cursor project v [NULL_loc] -∗ runtime w saved -∗
    WP vcall client (p,v) {{ a, ⌜val_to_loc a = Some NULL_loc⌝ ∗
      WP vcall client (p,v) {{ b, ⌜val_to_loc b = Some NULL_loc⌝ ∗
        cstring_fraction p.1 p.2 s ∗ cursor project v [NULL_loc] ∗
        runtime w (Some (err saved)) }} }}.
  Proof.
    iIntros (Hs) "Hfn Hlink Hf Hv Hw".
    iDestruct (both_copied policy γ η ρ empty none system tab project api with "Hlink") as "[_ Hn]".
    iPoseProof (wp_vbuild_null_spelled profile runtime owns project client api
      with "Hfn Hn") as "#Hapi".
    iPoseProof (wp_cursor_null client p v s mode w saved Hs with "Hapi Hf Hv Hw") as "H".
    iApply (wp_wand with "H"). iIntros (a) "($ & Hf & Hv & Hw)".
    by iApply (wp_cursor_null client p v s mode w (Some (err saved)) Hs with "Hapi Hf Hv Hw").
  Qed.
End Client.
