From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Mutation ProbeOverride.
From SnakeEyes.CAPI Require Import Binary Status Mutation.
From SnakeEyes.Examples.Mutation Require Import Code Proof.

Section Tables.
  Context `{!refinedcG Σ}.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Local Notation spec := (key_spec runtime receiver tables).

  (* The same collision scenarios exercise the distinct set and
     dictionary probing policies through their generated C clients. *)
  Lemma wp_membership kind s client api p q :
    fntbl_entry client (key_client (ContainsKey kind) api) -∗ spec (ContainsKey kind) api -∗
    receiver p 2%nat -∗ receiver q 4%nat -∗ runtime (start s) None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 4%nat ∗
      int_result runtime bool_code (member_result s) (final s) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_key_client runtime receiver tables (ContainsKey kind) client api
      p q 2%nat 4%nat (start s) eq_refl with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "Hv". by apply (membership kind s) in Hstep as [-> ->].
  Qed.

  Lemma wp_discard s client api p q :
    fntbl_entry client (impl_client_set_discard api) -∗ spec DiscardKey api -∗
    receiver p 2%nat -∗ receiver q 4%nat -∗ runtime (start s) None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 4%nat ∗
      int_result runtime bool_code (member_result s) (after_discard s) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_key_client runtime receiver tables DiscardKey client api
      p q 2%nat 4%nat (start s) eq_refl with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "Hv". by apply (discard s) in Hstep as [-> ->].
  Qed.
End Tables.
