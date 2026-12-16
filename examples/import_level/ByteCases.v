From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheScene
  ImportScene ByteImportScene ByteImportSchedule.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition RegisteredResult
  ByteImportExample.
From SnakeEyes.CAPI Require Import Unary Reference AsciiConversion Exception.
From SnakeEyes.Examples.ImportLevel Require Import ByteClients.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (ImportScene.state * option nat)}.
  Variable runtime : ImportScene.state -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Variable exception_type : ImportScene.state -> nat -> loc.
  Variable top api client occurred drop : loc.
  Local Notation during k := (discards (fixture k) runtime owned exception_type
    top api client occurred drop).
  Local Notation loan := AsciiConversion.name.
  Local Notation status k := (pending (answer k)).

  Definition finished k :=
    (∃ γ η, group_facts γ (records pool) ∗ counted γ pool η (closed k) ∅ (status k))%I.

  Theorem wp_case k arg :
    during k -∗ loan arg (input k) -∗ runtime (initial k) None -∗
    WP call_ptr client arg.1 {{ v,loan arg (input k) ∗
      ⌜indicator_value exception_type (closed k) (status k) v⌝ ∗
      runtime (closed k) (status k) ∗ finished k }}.
  Proof.
    iIntros "Hcalls Harg Hw". iMod (start_empty k) as (γ η) "[Hfacts Hstate]".
    iPoseProof (wp_closed (fixture k) runtime owned exception_type top api client occurred drop
      pool γ η arg (input k) (initial k) ∅ (answer k) (delivered k) (available k)
      (within_profile k) (recorded k) with "Hcalls Harg Hw Hstate") as "H".
    rewrite /finished -release_recorded.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & Hstate)".
    iExists γ,η. by iFrame.
  Qed.

  (* The C result and graph result both alias the decoded name. Each
     outlives the outer name release with its own occurrence. *)
  Local Notation alias := (Encoded LoaderReturnsName).
  Corollary wp_name_alias arg :
    calls (fixture alias) runtime owned top api -∗
    loan arg encoded -∗ runtime (initial alias) None -∗
    WP call_ptr top arg.1 {{ v,loan arg encoded ∗
      optional_ref owned (Some CacheScene.name) v ∗ runtime (delivered alias) None ∗
      ∃ γ η, group_facts γ (records pool) ∗ root γ CacheScene.name ∗
        counted γ pool η (delivered alias) {[+ CacheScene.name +]} None }}.
  Proof.
    iIntros "Hcalls Harg Hw". iMod (start_empty alias) as (γ η) "[Hfacts Hstate]".
    iPoseProof (wp_retained (fixture alias) runtime owned top api pool γ η
      arg encoded (initial alias) ∅ (answer alias) (delivered alias)
      (available alias) (within_profile alias) (recorded alias) with "Hcalls Harg Hw Hstate") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [$ $] & [Hr Hstate])".
    iExists γ,η. iFrame "Hfacts Hr". rewrite -(left_id ∅ disj_union {[+ CacheScene.name +]}).
    iExact "Hstate".
  Qed.

  (* The decoded name has been released before the output finalizer.
     That finalizer changes the cache before the indicator check. *)
  Corollary wp_last_owner arg :
    during LastOwner -∗ loan arg encoded -∗ runtime (initial LastOwner) None -∗
    WP call_ptr client arg.1 {{ v,loan arg encoded ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ⌜ImportScene.slot (delivered LastOwner) = Missing ∧ ImportScene.slot (closed LastOwner) = New⌝ ∗
      runtime (closed LastOwner) None ∗ finished LastOwner }}.
  Proof.
    iIntros "Hcalls Harg Hw".
    iPoseProof (wp_case LastOwner arg with "Hcalls Harg Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & $ & $)".
  Qed.

  Corollary wp_recovered arg :
    during Repaired -∗ loan arg invalid -∗ runtime (initial Repaired) None -∗
    WP call_ptr client arg.1 {{ v,loan arg invalid ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ⌜imports (closed Repaired) = [] ∧ ImportScene.slot (closed Repaired) = New⌝ ∗
      runtime (closed Repaired) None ∗ finished Repaired }}.
  Proof.
    iIntros "Hcalls Harg Hw". iPoseProof (wp_case Repaired arg with "Hcalls Harg Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & $ & $)".
  Qed.
End Cases.
