From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From SnakeEyes.Runtime Require Import Result Effects BufferExports BufferScene
  BufferCallbacks BufferCases BufferRoute.
From SnakeEyes.Iris Require Import Ownership GraphEdit GraphExport BufferExports.
From SnakeEyes.CAPI Require Import Unary Reference NumberLong.
From SnakeEyes.Examples.Conversion Require Import Code NumberLong.

Section Cases.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable loan owned : loc -> nat -> iProp Σ.
  Local Notation contract := (long_spec profile other runtime loan owned).

  Theorem wp_export k client api p :
    fntbl_entry client (impl_client_long api) -∗ contract api -∗
    loan p source -∗ runtime (start k) None -∗
    WP call_ptr client p {{ v, loan p source ∗
      new_ref_result runtime owned (answer k) (final k) v }}.
  Proof.
    exact (wp_long_known_client profile other runtime loan owned client api p
      source (start k) _ _ (number_at k)).
  Qed.

  Corollary wp_snapshot_error client api p :
    fntbl_entry client (impl_client_long api) -∗ contract api -∗
    loan p source -∗ runtime (start Partial) None -∗
    WP call_ptr client p {{ v, loan p source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (Scene Partial false true true
        [Request;Acquired;Copied;Helper;Dropped provisional None;
         Invalid (firstn 200 (bytes Partial)) None;Dropped saved (Some value_error);
         Notify (Some new_release) seen_after (Some value_error);Closed]) (Some value_error) }}.
  Proof. exact (wp_export Partial client api p). Qed.

  Corollary wp_unraisable client api p :
    fntbl_entry client (impl_client_long api) -∗ contract api -∗
    loan p source -∗ runtime (start Good) None -∗
    WP call_ptr client p {{ v, loan p source ∗ optional_ref owned (Some thirty_seven) v ∗
      runtime (Scene Good false false false
        [Request;Acquired;Copied;Built;Dropped saved None;
         Notify (Some old_release) (bytes Good) None;Unraisable release_error;Closed]) None }}.
  Proof. exact (wp_export Good client api p). Qed.
End Cases.

Section ActiveTable.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_mapG Σ unit (export_view nat unit)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable loan owned : loc -> nat -> iProp Σ.
  Local Notation current := (registered γ η κ BufferScene.heap table).
  Local Notation contract := (long_spec profile other current loan owned).

  (* The caller can separate the empty export authority again.
     All temporary registrations have ended, including after failure. *)
  Theorem wp_recover_table k client api p :
    fntbl_entry client (impl_client_long api) -∗ contract api -∗
    loan p source -∗ current (start k) None -∗
    WP call_ptr client p {{ v, loan p source ∗
      new_ref_result (edit_state γ BufferScene.heap η) owned (answer k) (final k) v ∗
      export_table (Ticket:=unit) (Id:=nat) (B:=unit) κ ∅ }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_export current loan owned k client api p with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". rewrite -(final_closed k).
    destruct (answer k); iDestruct "H" as "[Hr [Hw Ht]]"; by iFrame.
  Qed.
End ActiveTable.
