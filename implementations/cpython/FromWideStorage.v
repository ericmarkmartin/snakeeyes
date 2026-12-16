From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import UnicodeAllocation UnicodeClass UnicodeData UnicodeResult
  UCS4Header FromWideWord FromWideScanFrame FromWideFrame FromWideEntry FromWideClass
  FromWideAllocate FromWideRoom FromWideFill.

Local Open Scope Z_scope.

Definition fw_path s := CompactData (class_ascii (fw_class s)).

Section Build.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (K : loc -> iProp Σ) (R : iProp Σ).

  (* PyUnicode_New supplies an initialized header and an uninitialized
     payload. The consumer can publish its object only after receiving
     the exact filled payload, its kind byte and its length. *)
  Definition fw_fresh s h :=
    (⌜character_count s ≤ allocation_limit (fw_class s)⌝ ∗
      ucs_header h (fw_path s) (fw_width s) (character_count s) ∗
      native_room (data_pointer h (fw_path s)) (fw_width s) (length s))%I.

  Definition fw_storage s K h :=
    (fw_fresh s h ∗ (fw_payload h (fw_path s) s -∗ K h))%I.

  Definition fw_supply e s R K :=
    (∀ v u, ⌜val_to_Z v i64 = Some (character_count s)⌝ -∗
      ⌜val_to_Z u u32 = Some (wide_peak s)⌝ -∗
      WP Call (Val (fw_new e)) [Val v; Val u] {{ unicode_space R (fw_storage s K) }})%I.

  Lemma fw_supply_wand e s R K Φ :
    fw_supply e s R K -∗ (R -∗ Φ (val_of_loc NULL_loc)) -∗
    (∀ h, K h -∗ Φ (val_of_loc h)) -∗
    fw_constructor e s Φ (fw_storage s (λ h, Φ (val_of_loc h))).
  Proof.
    iIntros "Halloc Hfail Hok" (v u Hv Hu). iApply (wp_wand with "(Halloc [//] [//])").
    iIntros (x) "[[Hv HR]|Hok']".
    - iLeft. iFrame "Hv". by iApply "Hfail".
    - iRight. iDestruct "Hok'" as (h Hh) "(Htest & Hspace & Hclose)".
      iExists h. iFrame "Htest Hspace". iSplit; first done. iIntros "Hpayload".
      by iApply ("Hok" with "(Hclose Hpayload)").
  Qed.

  Definition fw_writer e links l s :=
    (result_entries e l ∗ fw_library e (fw_width s) ∗
      data_entries (fw_data e) links (fw_path s))%I.

  Theorem fw_build_from e links l r p s R K Φ :
    fw_regular s -> valid_text s -> has_layout_loc p (it_layout i32) ->
    fw_writer e links l s -∗ fw_supply e s R K -∗
    (R -∗ Φ (val_of_loc NULL_loc)) -∗ (∀ h, K h -∗ Φ (val_of_loc h)) -∗
    fw_build e r p s Φ.
  Proof.
    iIntros (Hreg Hvalid Hp) "(Hresult & Hlib & Hdata) Halloc Hfail Hok". iIntros (f) "Hargs Hm Hsrc".
    iPoseProof (fw_supply_wand with "Halloc Hfail Hok") as "Hnew".
    iApply (wps_fw_allocate with "Hargs Hm Hsrc Hnew").
    iIntros (h) "Hrecord Hsrc ((%Hlim & Hheader & Hroom) & Hclose)".
    by iApply (wps_fw_fill _ _ _ _ _ _ _ _ _ _ Hreg Hvalid Hp Hlim
      with "Hresult Hlib Hdata Hrecord Hheader Hsrc Hroom Hclose").
  Qed.
End Build.
