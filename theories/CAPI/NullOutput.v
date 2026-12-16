From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result MapResult.
From SnakeEyes.Iris Require Import Ownership Methods GraphHandles.
From SnakeEyes.CAPI Require Import Unary Reference ParseArgs HandleTable HandleDrop RootPointer
  PositionCount OutputCall WithTemporary.

Section Promotion.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ}.
  Variable γ : object_names.
  Variable tab : table Id.

  (* Success includes a call with a null argument. This differs from
     a failed parse which bypasses the call altogether. *)
  Definition when_success pin (out : api_result (option Id) Id) :=
    success_refs (λ _, promotes γ tab pin) out.

  Lemma on_object pin (out : api_result Id Id) :
    when_success pin (map_result Some out) ⊣⊢ pin_when γ tab pin out.
  Proof. by destruct out. Qed.

  Lemma wp_promote_null pin v :
    val_to_loc v = Some NULL_loc -> promotes γ tab pin -∗
    WP Call (Val pin) [Val v] {{ w, ⌜val_to_loc w = Some NULL_loc⌝ }}.
  Proof.
    iIntros (Hv) "#Hpin".
    iPoseProof ("Hpin" $! v None (λ y, ⌜y = None⌝)%I with "[//] []") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (w) "Hnext".
    iDestruct "Hnext" as (y Hy) "[_ ->]". done.
  Qed.

  (* The two null encodings need only decode to NULL. This argument
     does not assume that the bytes returned by pin equal those read. *)
  Lemma null_branch d pin release h v old (Φ : val -> iProp Σ) :
    val_to_Z v i32 = Some 1 -> val_to_loc old = Some NULL_loc ->
    cell d old -∗ promotes γ tab pin -∗
    (∀ w, ⌜val_to_loc w = Some NULL_loc⌝ -∗ cell d old -∗
      WP call_ptr release h {{ _, Φ w }}) -∗
    OutputCall.branch d pin (saved_pointer release Φ h) v.
  Proof.
    iIntros (Hv Hold) "[[%Hd %Hval] Hd] Hpin H".
    iRight. iSplit; first done.
    iApply (wp_deref with "Hd"); [by right|apply val_to_of_loc|done|exact Hval|].
    iNext. iIntros (st) "Hd".
    have Hcast : mem_cast_id old PtrOp by intros st'; rewrite /mem_cast /= Hold.
    rewrite Hcast. iPoseProof (wp_promote_null pin old Hold with "Hpin") as "Hnext".
    iApply (wp_wand with "Hnext"). iIntros (w Hw).
    iSplit; first by iPureIntro; exists NULL_loc.
    iApply ("H" with "[//] [Hd]"). by iFrame.
  Qed.
End Promotion.
