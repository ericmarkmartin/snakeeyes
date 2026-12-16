From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary StringBuffers.
From SnakeEyes.CPython Require Import UnicodeState UTF8ViewFields UTF8ViewFlags UTF8ViewRead
  UTF8ViewSlot UTF8ViewFrame UTF8ViewWarm UTF8ViewApi UTF8ViewClients.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Section External.
  Context `{!refinedcG Σ}.

  (* The cache may have a different byte length from the source string.
     The state byte rules out only the compact ASCII case. *)
  Definition external_view p k bytes :=
    (∃ n, ⌜utf8_inline n = false⌝ ∗ state_byte p n ∗
      view_cache p k (Z.of_nat (length bytes)) ∗ k ↦ terminated bytes)%I.

  Lemma external_view_kept p k bytes :
    external_view p k bytes -∗ view_kept p k (byte_val <$> bytes) (external_view p k bytes).
  Proof.
    iIntros "(%n & %Hinline & Hstate & Hcache & Hbytes)".
    iDestruct (state_byte_share with "Hstate") as "[Hstate Hsave]".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbounds".
    iDestruct (loc_in_bounds_ptr_in_range with "Hbounds") as %[Hlo _].
    change (1 ≤ k.2) in Hlo.
    iExists bytes, 1%Qp. iSplit.
    { iPureIntro. split; first lia. split; first done. by apply Qp.le_lteq; right. }
    rewrite /character_count length_fmap. iFrame "Hbytes".
    iSplitL "Hstate Hcache".
    { iExists n. rewrite Hinline /view_route. by iFrame. }
    iIntros "(%other & Hother & Hroute) Hbytes".
    iDestruct (state_byte_agree with "Hsave Hother") as %<-.
    rewrite Hinline /view_route. iExists n. by iFrame.
  Qed.

  Theorem wp_client_utf8_cached client api e p q old k bytes :
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api e -∗
    view_receiver p true -∗ external_view p k bytes -∗ size_out q old None -∗
    WP call_pair client p q {{ v, view_receiver p true ∗
      view_written q old (Z.of_nat (length bytes)) ∗
      read_loan k (byte_val <$> bytes) v (external_view p k bytes) }}.
  Proof.
    iIntros "Hclient Hentries Hp Hview Hslot".
    iDestruct (external_view_kept with "Hview") as "Hkept".
    iPoseProof (wp_client_utf8_hot with "Hclient Hentries Hp Hkept Hslot")
      as "Hrun". by rewrite /character_count length_fmap.
  Qed.
End External.
