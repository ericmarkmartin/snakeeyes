From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata.
From SnakeEyes.Iris Require Import Contract Metadata.
From SnakeEyes.CAPI Require Import CString Binding.
Require SnakeEyes.CAPI.WideText.

Definition words data := WideText.units Runtime.WideText.Wide (Runtime.WideText.terminated data).

Section Metadata.
  Context `{!refinedcG Σ}.
  Variable b : build.
  Variable address : information -> loc.
  Variable configured : paths -> iProp Σ.

  Definition entry (api : loc) : binding Σ unit loc :=
    caesium_binding (λ _ : unit, Call (Val api) []) (λ v p, val_to_loc v = Some p).

  Definition static (p : loc) data : iProp Σ :=
    (∃ q, ⌜p.2 ≠ 0 ∧ (q < 1)%Qp⌝ ∗ cstring_fraction p q data)%I.

  Definition info_api key api := info_spec b address static key (entry api).

  Definition wide (p : loc) q data : iProp Σ :=
    (⌜p.2 ≠ 0 ∧ (q < 1)%Qp ∧ has_layout_loc p (it_layout i32) ∧
      Forall (λ c, c ∈ i32 ∧ c ≠ 0) data⌝ ∗ p ↦{q} words data)%I.

  Definition path_api key api := path_spec NULL_loc configured wide key (entry api).

  Lemma wp_unset key api :
    path_api key api -∗ configured empty_paths -∗
    WP Call (Val api) [] {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ configured empty_paths }}.
  Proof.
    iIntros "Hapi Hconfig".
    iPoseProof (run_unset NULL_loc configured wide key (entry api)
      with "Hapi Hconfig") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (p Hv) "[-> $]". done.
  Qed.

  Definition initial_post settings key v : iProp Σ :=
    (∃ p, ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      ((⌜p = NULL_loc ∧ initial settings key = 0⌝ ∗ configured settings) ∨
       (∃ q word, ⌜p ≠ NULL_loc ∧ has_layout_loc p (it_layout i32) ∧
                     val_to_Z word i32 = Some (initial settings key)⌝ ∗
        p ↦{q} word ∗ (p ↦{q} word -∗ configured settings))))%I.

  (* Reading the first word also works on an empty but present field.
     The client must restore that word before releasing the configuration. *)
  Lemma wp_initial key api settings :
    path_api key api -∗ configured settings -∗
    WP Call (Val api) [] {{ initial_post settings key }}.
  Proof.
    iIntros "#Hapi Hconfig".
    iPoseProof ("Hapi" with "Hconfig") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (p Hv) "H". iExists p. iSplit; first done.
    rewrite /path_result /initial. destruct (field settings key) as [data|]; last first.
    { iDestruct "H" as "[-> Hconfig]". iSplitR; first iApply wp_if_precond_null. iLeft. by iFrame. }
    iDestruct "H" as "[%Hnz H]".
    iDestruct "H" as (q) "[[%Hvalid Hwords] Hclose]".
    destruct Hvalid as [Haddr [Hq [Hp Hdata]]].
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hwords") as "#Hbounds".
    iSplitR; first by iApply wp_if_precond_alloc. iRight.
    have Hfit : hd 0 data ∈ i32.
    { destruct data as [|c rest]; first done. inversion Hdata. simpl. tauto. }
    destruct (val_of_Z_is_Some None i32 (hd 0 data) Hfit) as [word Hword].
    have Hvalue := val_to_of_Z _ _ _ _ Hword.
    have Hprefix : ∃ rest, words data = word ++ rest.
    { have <- : i2v (hd 0 data) i32 = word by rewrite /i2v Hword.
      destruct data as [|c rest]; [exists []|exists (words rest)]; done. }
    destruct Hprefix as [tail Hprefix]. rewrite Hprefix heap_mapsto_app.
    iDestruct "Hwords" as "[Hword Htail]". iExists q, word. iFrame "Hword". iSplit; first done.
    iIntros "Hword". iApply "Hclose". rewrite /wide Hprefix heap_mapsto_app. by iFrame.
  Qed.
End Metadata.
