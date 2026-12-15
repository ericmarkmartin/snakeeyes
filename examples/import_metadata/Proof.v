From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects AsciiConversion ImportMetadata.
From SnakeEyes.CAPI Require Import Unary Nullary Stack Exception AsciiConversion ImportMetadata.
From SnakeEyes.Examples.ImportMetadata Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : import_data W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.

  Lemma wp_number client api :
    fntbl_entry client (impl_client_number api) -∗
    number_api m runtime api -∗ number_api m runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hw". iApply (wp_forward_nullary with "Hfn").
    by iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_tag client api tag address :
    fntbl_entry client (impl_client_tag api) -∗
    tag_api tag address api -∗ tag_api tag address client.
  Proof. iIntros "#Hfn #Hapi !>". by iApply (wp_forward_nullary with "Hfn"). Qed.

  Lemma wp_indicator client check api w :
    fntbl_entry client (impl_client_indicator check api) -∗
    number_api m runtime api -∗ occurred_spec runtime exception_type check -∗
    runtime w None -∗
    WP Call (Val client) [] {{ v, ∃ out after,
      ⌜magic_number m (max_int i64) w out after⌝ ∗
      ⌜indicator_value exception_type after (pending out) v⌝ ∗ runtime after (pending out) }}.
  Proof.
    iIntros "Hfn #Hapi #Hcheck Hw". iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "(Hapi Hw)"). iIntros (v) "H".
    iDestruct "H" as (out _) "H". iDestruct "H" as (after Hout) "[_ Hw]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "(Hcheck Hw)"). iIntros (r) "H".
    iApply wps_return. iExists out, after. by iFrame.
  Qed.

  Lemma wp_compare client api compare tag address p q data :
    fntbl_entry client (impl_client_compare api compare) -∗
    tag_api tag address api -∗ compare_api compare -∗ name (p,q) data -∗
    WP call_ptr client p {{ v, name (p,q) data ∗
      ⌜val_to_Z v i32 = Some (compare_bytes None tag data)⌝ }}.
  Proof.
    iIntros "Hfn #Hapi #Hcompare Hp". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_wand with "Hapi"). iIntros (v) "H".
    iDestruct "H" as (k Hv) "[_ H]". iDestruct "H" as (frac [Hnz _]) "Hname".
    destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
    iPoseProof ("Hcompare" $! (k,frac) (p,q) tag data with "Hname Hp") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (z) "H". iDestruct "H" as (n Hz) "(-> & _ & Hp)".
    iApply wps_return. iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End Clients.
