From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Conversion IndexedInteger IndexedResult
  StringBuffers LongConversion RadixRoundTrip.
From SnakeEyes.Iris Require Import Contract RetainedBuffer ReuseInput.
Require SnakeEyes.Iris.RadixRoundTrip.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Binding Conversion IndexedResult
  StringBuffers TerminatedPrefix CheckedPointer WithTemporary.
Require SnakeEyes.CAPI.AsciiConversion.
Require SnakeEyes.CAPI.LongConversion.

Definition parse_call (api k : loc) :=
  Call (Val api) [Val k; Val NULL_loc; Val (i2v 0 i32)].

Section Pointers.
  Context `{!refinedcG Σ}.

  Definition after_view parse drop (Φ : val -> iProp Σ) h :=
    on_pointer (WP call_ptr drop h {{ _, Φ (val_of_loc NULL_loc) }})%I
      (λ k, WP parse_call parse k {{ saved_pointer drop Φ h }})%I.
  Definition after_format fetch parse drop (Φ : val -> iProp Σ) :=
    on_pointer (Φ (val_of_loc NULL_loc))
      (λ h, WP call_pair fetch h NULL_loc {{ after_view parse drop Φ h }})%I.

  Lemma read_prefix :
    ⊢ expose (Σ:=Σ) read_loan pointer_value wp_if_precond AsciiConversion.name prefix.
  Proof.
    iIntros "!>" (k data v R) "H". iDestruct (lend_prefix with "H") as "($ & $ & H)".
    iDestruct "H" as (q _) "H". by iExists q.
  Qed.

  Lemma read_returns : ⊢ close (Σ:=Σ) read_loan (λ v k, val_to_loc v = Some k).
  Proof.
    iIntros "!>" (k data v R) "[%Hk Hloan]". iSplit; first done.
    iDestruct "Hloan" as (p bytes q H) "[Hbytes Hclose]". by iApply "Hclose".
  Qed.
End Pointers.

Section Contract.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable buffers : buffer_model W O loc E.
  Variable parser : long_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation action := (RadixRoundTrip.roundtrip m f buffers parser).
  Local Notation release := (LongConversion.release parser).

  Definition retained := trade runtime owned (utf8_view buffers) read_loan.

  Lemma retained_by_reopening :
    reopen runtime owned (utf8_view buffers) read_loan (λ v k, val_to_loc v = Some k) -∗
    retained.
  Proof.
    iIntros "H". by iApply (trade_by_reopen with "[] H"); iApply read_returns.
  Qed.

  Definition post p x b w := conversion_post runtime receiver owned p x (action x b w).

  Theorem wp_start make fetch parse drop p i b x w :
    radix_value i b ->
    spelling_spec m f runtime receiver owned make -∗ utf8_api buffers runtime owned fetch -∗
    retained -∗ LongConversion.parse_api parser runtime owned parse -∗
    decref_spec runtime owned release drop -∗ owned_test owned wp_if_precond -∗
    receiver p x -∗ runtime w None -∗
    WP call_index make p i {{ after_format fetch parse drop (post p x b w) }}.
  Proof.
    iIntros (Hi) "Hmake Hfetch Hretained Hparse Hdrop Htest Hp Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (Iris.RadixRoundTrip.view_utf8 buffers runtime owned read_loan pointer_value
      size_out (projected_binding (λ a : loc * loc, call_pair fetch a.1 a.2) id) NULL_loc
      with "[] Hfetch") as "Hview"; first done.
    iPoseProof (Iris.RadixRoundTrip.parse_prefix parser runtime owned pointer_value
      AsciiConversion.name LongConversion.end_slot AsciiConversion.radix
      (projected_binding (λ a : loc * Qp * loc * val,
        Call (Val parse) [Val a.1.1.1; Val a.1.2; Val a.2]) id) NULL_loc None (i2v 0 i32)
      with "[] Hparse") as "Hread"; [done|done|].
    iPoseProof (Iris.RadixRoundTrip.run_roundtrip m f buffers parser runtime receiver owned
      pointer_value wp_if_precond radix_value read_loan pointer_value wp_if_precond
      AsciiConversion.name (val_of_loc NULL_loc) (projected_binding (base_expr make) id)
      _ _ (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt)) p i b x w Hi
      with "Hmake Hview Hretained [] Hread Hdrop Htest Hp Hw") as "H";
      [apply val_to_of_loc|iApply read_prefix|].
    iApply (wp_wand with "H"). iIntros (v) "[[%Hv Hnull]|H]".
    - iLeft. iSplit; first done.
      iPoseProof ("Hnull" $! (val_of_loc NULL_loc) with "[]") as "[$ Hr]"; first by iPureIntro; apply val_to_of_loc.
      by iEval (rewrite -object_post_equiv) in "Hr".
    - iRight. iDestruct "H" as (h [Hv Hnz]) "[Htest H]".
      iExists h. iSplit; first done. iFrame "Htest".
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iApply (wp_wand with "H"). iIntros (bytes) "[[%Hnone [_ Hdrop]]|H]".
      + iLeft. iSplit; first done.
        iApply (wp_wand with "Hdrop"). iIntros (u) "[$ H]". by iEval (rewrite -object_post_equiv) in "H".
      + iRight. iDestruct "H" as (k q Hbytes) "[Htest H]".
        iExists k. iSplit; first done. iFrame "Htest".
        iApply (wp_wand with "H"). iIntros (r) "[%Hr H]". iSplit.
        * iPureIntro. destruct Hr as [[h'|] Hr]; [exists h'; exact (proj1 Hr)|by exists NULL_loc].
        * iApply (wp_wand with "H"). iIntros (u) "[$ H]". by iEval (rewrite -object_post_equiv) in "H".
  Qed.
End Contract.
