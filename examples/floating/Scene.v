From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From SnakeEyes.Runtime Require Import Result Effects FloatText BufferExports BufferScene
  FloatScene FloatCases.
From SnakeEyes.Iris Require Import Ownership GraphEdit GraphExport BufferExports.
From SnakeEyes.CAPI Require Import Unary Reference Floating FloatText.
From SnakeEyes.Examples.Floating Require Import Code Input.

Section Cases.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable loan owned : loc -> nat -> iProp Σ.
  Local Notation reader := (model gname).
  Local Notation contract := (input_spec reader runtime loan owned).

  Theorem wp_scene k client api p :
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    loan p source -∗ runtime (start k) None -∗
    WP call_ptr client p {{ v, loan p source ∗ new_ref_result runtime owned
      (outcome k) (final k) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_float_input reader runtime loan owned client api with "Hfn Hapi") as "H".
    iEval (rewrite input_equiv) in "H".
    iApply (wp_wand with "(H Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hout".
    by apply (conversion_at gname k) in Hstep as [-> ->].
  Qed.

  Corollary wp_rebound client api p :
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    loan p source -∗ runtime (start Partial) None -∗
    WP call_ptr client p {{ v, loan p source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (Scene Partial false true true
        [Request;Acquired;Copied;Invalid (firstn 8 BufferSpelling.large) None;
         Notify (Some new_release) [50;51;52;53;54;55;56;57]%Z (Some value_error);
         Closed;Dropped saved (Some value_error)]) (Some value_error) }}.
  Proof. rewrite -partial_result. exact (wp_scene Partial client api p). Qed.

  Corollary wp_failed_repr client api p :
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    loan p source -∗ runtime (start Malformed) None -∗
    WP call_ptr client p {{ v, loan p source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (Scene Malformed false true true
        [Request;Acquired;Copied;BadLiteral;Invalid [255%Z] (Some syntax_error);
         Notify (Some new_release) [255%Z] (Some worker_error);
         Unraisable release_error;Closed;Dropped saved (Some worker_error)])
        (Some worker_error) }}.
  Proof. rewrite -failing_repr. exact (wp_scene Malformed client api p). Qed.

  Corollary wp_returned client api p :
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    loan p source -∗ runtime (start Good) None -∗
    WP call_ptr client p {{ v, loan p source ∗ optional_ref owned (Some thirty_seven) v ∗
      runtime (Scene Good false false false
        [Request;Acquired;Copied;Built;Notify (Some old_release) [48;51;55]%Z None;
         Unraisable release_error;Closed;Dropped saved None]) None }}.
  Proof. exact (wp_scene Good client api p). Qed.
End Cases.

Section ActiveTable.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_mapG Σ unit (export_view nat unit)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable loan owned : loc -> nat -> iProp Σ.
  Local Notation current := (registered γ η κ BufferScene.heap table).
  Local Notation contract := (input_spec (model gname) current loan owned).

  Theorem wp_closed k client api p :
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    loan p source -∗ current (start k) None -∗
    WP call_ptr client p {{ v, loan p source ∗
      new_ref_result (edit_state γ BufferScene.heap η) owned (outcome k) (final k) v ∗
      export_table (Ticket:=unit) (Id:=nat) (B:=unit) κ ∅ }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_scene current loan owned k client api p with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". rewrite -(final_closed k).
    destruct (outcome k); iDestruct "H" as "[Hr [Hw Ht]]"; by iFrame.
  Qed.
End ActiveTable.
