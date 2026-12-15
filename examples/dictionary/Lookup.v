From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dictionary Mutation Lookup ProbeOverride.
From SnakeEyes.CAPI Require Import Binary Ternary Reference Dictionary DictionaryProbe.
From SnakeEyes.Examples.Dictionary Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable live : world -> nat -> Prop.
  Variable address : world -> nat -> loc.
  Local Notation model := ProbeOverride.dictionary.
  Local Notation answer s := (advertised Dictionary snd s).
  Local Notation item s := (encode_result id None (answer s)).1.
  Local Notation checked := (dict_get_spec model runtime receiver live address Checked).
  Local Notation legacy_api := (legacy_spec probes data is_key_error report clear
    runtime receiver live address).

  Lemma wp_promote_probe s client get retain p q :
    fntbl_entry client (impl_client_dict_promote get retain) -∗
    checked get -∗ xnewref_spec runtime owned live address retain -∗
    receiver p 2%nat -∗ receiver q 4%nat -∗ runtime (start s) None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 4%nat ∗
      optional_ref owned (item s) v ∗ runtime (final s) (pending (answer s)) }}.
  Proof.
    iIntros "Hfn Hget Hretain Hp Hq Hw".
    iPoseProof (wp_dict_promote_client model runtime receiver owned live address
      client get retain p q 2%nat 4%nat (start s) eq_refl with "Hfn Hget Hretain Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hlookup) "Hresult".
    apply (dictionary_value s) in Hlookup as [-> ->]. by destruct s.
  Qed.

  Lemma wp_owned_probe s client get p q slot :
    fntbl_entry client (impl_client_dict_ref get) -∗ dict_ref_spec model runtime receiver owned get -∗
    receiver p 2%nat -∗ receiver q 4%nat -∗ slot ↦|void*| -∗ runtime (start s) None -∗
    WP call_three client p (val_of_loc q) slot {{ status, receiver p 2%nat ∗ receiver q 4%nat ∗
      ⌜val_to_Z status i32 = Some (optional_status (answer s))⌝ ∗
      ∃ ptr : loc, slot ↦ val_of_loc ptr ∗ optional_ref owned (item s) (val_of_loc ptr) ∗
        runtime (final s) (pending (answer s)) }}.
  Proof.
    iIntros "Hfn Hget Hp Hq Hslot Hw".
    iPoseProof (wp_dict_ref_client model runtime receiver owned client get p q slot
      2%nat 4%nat (start s) eq_refl with "Hfn Hget Hp Hq Hslot Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after ptr Hlookup Hv) "[Hslot Hresult]".
    apply (dictionary_value s) in Hlookup as [-> ->]. iSplit; first done.
    iExists ptr. iFrame "Hslot". by destruct s.
  Qed.

  Lemma wp_legacy_error s after client api p q :
    effect_at (legacy 2%nat 4%nat) (start s) (Returned None) after ->
    fntbl_entry client (impl_client_dict_get api) -∗ legacy_api api -∗
    receiver p 2%nat -∗ receiver q 4%nat -∗ runtime (start s) None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 4%nat ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hknown) "Hfn #Hget Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply (wp_wand with "(Hget [//] Hp Hq Hw)"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out last Hout) "Hresult". by apply Hknown in Hout as [-> ->].
  Qed.

  Corollary wp_hash_reported client api p q :
    fntbl_entry client (impl_client_dict_get api) -∗ legacy_api api -∗
    receiver p 2%nat -∗ receiver q 4%nat -∗ runtime (start HashFailure) None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 4%nat ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (emit (return_hash HashFailure) (Report KeyFailure)) None }}.
  Proof. exact (wp_legacy_error _ _ _ _ _ _ legacy_hash). Qed.

  Corollary wp_comparison_cleared client api p q :
    fntbl_entry client (impl_client_dict_get api) -∗ legacy_api api -∗
    receiver p 2%nat -∗ receiver q 4%nat -∗ runtime (start EqualityFailure) None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 4%nat ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (emit failure_world (Clear KeyFailure)) None }}.
  Proof. exact (wp_legacy_error _ _ _ _ _ _ legacy_equal). Qed.
End Clients.
