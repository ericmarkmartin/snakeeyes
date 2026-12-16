From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Constants StatefulDecode UTF8Roundtrip.
From SnakeEyes.CAPI Require Import Unary Binary Indexed CString Reference ObjectCall
  Codecs Text Constants TemporaryInt.
From SnakeEyes.Examples.Text Require Import Code Proof.

Local Open Scope Z_scope.

Section Outcomes.
  Context {W O E : Type}.
  Variable model : codec_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Local Notation decode := (decode_call model UTF8 None).
  Local Notation make := (ordinal (Codecs.strings model)).

  (* The identity test precedes both releases. Each release can change
     the world, including through finalization of an unrelated object. *)
  Inductive byte_comparison n w : Z -> option E -> W -> Prop :=
  | DecodeError err after :
      decode [n] w (Raised err) after -> byte_comparison n w (-1) (Some err) after
  | OrdinalError x mid err raised after :
      decode [n] w (Returned x) mid -> make n mid (Raised err) raised ->
      release x (Some err) raised after -> byte_comparison n w (-1) (Some err) after
  | Compared x mid y before r next after :
      decode [n] w (Returned x) mid -> make n mid (Returned y) before ->
      identity x y r -> release y None before next -> release x None next after ->
      byte_comparison n w r None after.
End Outcomes.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition identity_loan :=
    (□ ∀ p x w, owned p x -∗ runtime w None -∗
      ⌜borrowed live address w (Some x) (val_of_loc p)⌝ ∗ wp_if_precond p ∗
      owned p x ∗ runtime w None)%I.

  Definition comparison_post n w v :=
    (∃ r err after, ⌜val_to_Z v i32 = Some r ∧ byte_comparison model release n w r err after⌝ ∗
      runtime after err)%I.

  Lemma wp_compare_ordinal helper make drop same p b x w mid :
    p.2 ≠ 0 -> decode_call model UTF8 None [byte_val b] w (Returned x) mid ->
    fntbl_entry helper (impl_same_ordinal make drop same) -∗
    ordinal_spec (Codecs.strings model) runtime owned make -∗
    identity_spec runtime live address same -∗ decref_spec runtime owned release drop -∗
    identity_loan -∗ owned p x -∗ runtime mid None -∗
    WP ascii_compare helper b p {{ saved_result i32 drop (comparison_post (byte_val b) w) p }}.
  Proof.
    iIntros (Hnonnull Hdecode) "Hfn #Hmake #Hsame #Hdrop #Hloan Hx Hw".
    have Hi := val_to_of_Z _ _ _ _ (promoted_octet b).
    iApply (wp_same_ordinal _ _ _ _ _ _ _ _ Hi with "Hfn").
    iPoseProof ("Hmake" $! (i2v (byte_val b) i32) (byte_val b) mid with "[] Hw") as "Hrun"; first done.
    iEval (rewrite -object_effect_equiv) in "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "H".
    iDestruct "H" as ([y|err] before Hmake) "H".
    - iDestruct "H" as "[Hy Hw]". iDestruct "Hy" as (q [Hv Hnz]) "Hy".
      iDestruct ("Hloan" with "Hy Hw") as "(%Hq & Htest & Hy & Hw)".
      iDestruct ("Hloan" with "Hx Hw") as "(%Hp & _ & Hx & Hw)".
      iExists q. iFrame "Htest". iSplit; first done. iRight. iSplit; first done.
      iPoseProof ("Hsame" $! p q x y before None with "[//] [//] Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[%Hsame Hw]".
      destruct Hsame as (n & Hr & Hsame). iSplit; first by iPureIntro; exists n.
      iPoseProof ("Hdrop" $! (val_of_loc q) (Some y) before None with "[Hy] Hw") as "Hrun".
      { iExists q. iFrame. iPureIntro. by rewrite val_to_of_loc. }
      iApply (wp_wand with "Hrun"). iIntros (z) "H".
      iDestruct "H" as (next Hy) "Hw". iSplit; first by iPureIntro; exists n.
      iPoseProof ("Hdrop" $! (val_of_loc p) (Some x) next None with "[Hx] Hw") as "Hrun".
      { iExists p. iFrame. iPureIntro. rewrite val_to_of_loc. naive_solver. }
      iApply (wp_wand with "Hrun"). iIntros (z') "H". iDestruct "H" as (after Hx) "Hw".
      iExists n, None, after. iFrame. iPureIntro. split; first done.
      by eapply Compared; eassumption.
    - iDestruct "H" as "[%Hv Hw]".
      iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. iSplit; first by iPureIntro; exists (-1).
      iPoseProof ("Hdrop" $! (val_of_loc p) (Some x) before (Some err) with "[Hx] Hw") as "Hrun".
      { iExists p. iFrame. iPureIntro. by rewrite val_to_of_loc. }
      iApply (wp_wand with "Hrun"). iIntros (z) "H". iDestruct "H" as (after Hx) "Hw".
      iExists (-1), (Some err), after. iFrame. iPureIntro. split; first done.
      by eapply OrdinalError; eassumption.
  Qed.

  Theorem wp_ascii_identity_api client helper decode make drop same b w :
    fntbl_entry client (impl_client_ascii_identity decode drop helper) -∗
    fntbl_entry helper (impl_same_ordinal make drop same) -∗
    decoder_spec model runtime owned UTF8 decode -∗
    ordinal_spec (Codecs.strings model) runtime owned make -∗
    identity_spec runtime live address same -∗ decref_spec runtime owned release drop -∗
    identity_loan -∗ runtime w None -∗
    WP Call (Val client) [Val [MByte b None]] {{ comparison_post (byte_val b) w }}.
  Proof.
    iIntros "Hclient Hhelper #Hdecode Hmake Hsame Hdrop #Hloan Hw".
    iApply (wp_ascii_identity with "Hclient"). iIntros (a) "Ha".
    iPoseProof ("Hdecode" $! a (i2v 1 i64) NULL_loc [byte_val b] None w
      with "[] Ha [] Hw") as "Hrun"; try done.
    iEval (rewrite -object_resources_equiv) in "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[[$ _] H]".
    iDestruct "H" as ([x|err] mid Hdecode) "H".
    - iDestruct "H" as "[Hx Hw]". iDestruct "Hx" as (p [Hv Hnz]) "Hx".
      iDestruct ("Hloan" with "Hx Hw") as "(_ & Htest & Hx & Hw)".
      iExists p. iFrame "Htest". iSplit; first done. iRight. iSplit; first done.
      by iApply (wp_compare_ordinal _ _ _ _ _ _ _ _ _ Hnz Hdecode
        with "Hhelper Hmake Hsame Hdrop Hloan Hx Hw").
    - iDestruct "H" as "[%Hv Hw]".
      iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. iExists (-1), (Some err), mid. iFrame.
      iPureIntro. split; first done. by apply DecodeError.
  Qed.

  (* A single non-ASCII octet never forms a complete UTF-8 scalar.
     Even the default handler requires explicit strictness evidence. *)
  Lemma malformed_octet n :
    128 ≤ n -> ¬ decodable UTF8 [n].
  Proof.
    intros Hn. apply malformed_utf8.
    change (scan 1 U8 Native false [n] = None). cbn [scan]. unfold read_next.
    rewrite /read8 (proj2 (Z.ltb_ge _ _) Hn).
    repeat case_match; done.
  Qed.

  Corollary wp_high_octet client helper decode drop b w :
    128 ≤ byte_val b -> strict_handler model w UTF8 None ->
    fntbl_entry client (impl_client_ascii_identity decode drop helper) -∗
    decoder_spec model runtime owned UTF8 decode -∗ runtime w None -∗
    WP Call (Val client) [Val [MByte b None]] {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      ∃ err after, ⌜decode_call model UTF8 None [byte_val b] w (Raised err) after⌝ ∗
        runtime after (Some err) }}.
  Proof.
    iIntros (Hb Hstrict) "Hclient #Hdecode Hw".
    iApply (wp_ascii_identity with "Hclient"). iIntros (a) "Ha".
    iPoseProof ("Hdecode" $! a (i2v 1 i64) NULL_loc [byte_val b] None w
      with "[] Ha [] Hw") as "Hrun"; try done.
    iEval (rewrite -object_resources_equiv) in "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[[$ _] H]".
    iDestruct "H" as ([x|err] after Hdecode) "H".
    - destruct Hdecode as [_ [s [[_ Hvalid] Hrelated]]]. exfalso.
      apply (malformed_octet _ Hb). exists s. split; first done. by apply Hrelated; left.
    - iDestruct "H" as "[%Hv Hw]".
      iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. iSplit; first done. iExists err, after. by iFrame.
  Qed.
End Client.
