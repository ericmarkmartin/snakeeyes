From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Integer Exception.
From SnakeEyes.CAPI Require Import Nullary Unary Integer Exception.
From SnakeEyes.Examples.Integer Require Import Code.

Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable payload : World -> Object -> option Z.
  Variable raise_error : conversion_error -> World -> Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.
  Variable exception_type : World -> Exception -> loc.

  Lemma wp_as_ssize_client client convert p o w :
    fntbl_entry client (impl_client_as_ssize convert) -∗
    as_ssize_spec payload raise_error runtime receiver convert -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ as_ssize_post payload raise_error runtime receiver p o w }}.
  Proof.
    iIntros "Hclient #Hapi Hp Hw". iApply (wp_forward_ptr with "Hclient").
    iApply ("Hapi" with "Hp Hw").
  Qed.

  Definition conversion_probe_post p o w v : iProp Σ :=
    (receiver p o ∗
     match as_ssize (max_int ssize_t) (payload w o) with
     | Returned _ => ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime w None
     | Raised why => ∃ e after, ⌜raise_error why w e after⌝ ∗
         ⌜indicator_value exception_type after (Some e) v⌝ ∗ runtime after (Some e)
     end)%I.

  (* Both generated clients discard the conversion value and return a
     nullary query. Keep the conversion resources for the second call. *)
  Local Lemma wp_after_conversion client query convert p o w (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_conversion_error query convert) -∗
    as_ssize_spec payload raise_error runtime receiver convert -∗ receiver p o -∗ runtime w None -∗
    (∀ r, as_ssize_post payload raise_error runtime receiver p o w r -∗
       WP Call (Val query) [] {{ Φ }}) -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hclient #Hconvert Hp Hw Hquery". iApply (wp_unary with "Hclient").
    iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "(Hconvert Hp Hw)"). iIntros (r) "Hconverted".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "(Hquery Hconverted)"). iIntros (v) "Hv".
    iApply wps_return. iFrame "Hv". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.

  Lemma wp_conversion_probe client occurred convert p o w :
    fntbl_entry client (impl_client_conversion_error occurred convert) -∗
    as_ssize_spec payload raise_error runtime receiver convert -∗
    occurred_spec runtime exception_type occurred -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ conversion_probe_post p o w }}.
  Proof.
    iIntros "Hclient #Hconvert #Hoccurred Hp Hw".
    iApply (wp_after_conversion with "Hclient Hconvert Hp Hw").
    iIntros (r) "[Hp Hconverted]". rewrite /conversion_probe_post.
    destruct (as_ssize (max_int ssize_t) (payload w o)) as [n|why].
    - iDestruct "Hconverted" as "[_ Hw]".
      iApply (wp_wand with "(Hoccurred Hw)"). iIntros (v) "[%Hnull Hw]". by iFrame.
    - iDestruct "Hconverted" as "[_ Herror]". iDestruct "Herror" as (e after Hwhy) "Hw".
      iApply (wp_wand with "(Hoccurred Hw)"). iIntros (v) "[%Htype Hw]".
      iFrame "Hp". iExists e, after. by iFrame.
  Qed.

  Corollary wp_probe_minus_one client occurred convert p o w :
    payload w o = Some (-1) ->
    fntbl_entry client (impl_client_conversion_error occurred convert) -∗
    as_ssize_spec payload raise_error runtime receiver convert -∗
    occurred_spec runtime exception_type occurred -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p o ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime w None }}.
  Proof.
    iIntros (Hminus) "Hclient Hconvert Hoccurred Hp Hw".
    iPoseProof (wp_conversion_probe with "Hclient Hconvert Hoccurred Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    by rewrite /conversion_probe_post Hminus.
  Qed.

  Variable release : Exception -> World -> World -> Prop.

  Lemma wp_clear_and_check client clear occurred w err :
    fntbl_entry client (impl_client_clear_and_check clear occurred) -∗
    clear_spec runtime release clear -∗ occurred_spec runtime exception_type occurred -∗ runtime w err -∗
    WP Call (Val client) [] {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ after, ⌜clear_effect release err w after⌝ ∗ runtime after None }}.
  Proof.
    iIntros "Hfn #Hclear #Hoccurred Hw".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "(Hclear Hw)"). iIntros (ignored) "Hpost".
    iDestruct "Hpost" as (after Heffect) "Hw".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "(Hoccurred Hw)"). iIntros (v) "[%Hnull Hw]".
    iApply wps_return. iSplit; first done. iExists after. by iFrame.
  Qed.

  Lemma wp_discard_conversion client helper convert clear occurred p o w :
    fntbl_entry client (impl_client_discard_conversion convert helper) -∗
    fntbl_entry helper (impl_client_clear_and_check clear occurred) -∗
    as_ssize_spec payload raise_error runtime receiver convert -∗
    clear_spec runtime release clear -∗ occurred_spec runtime exception_type occurred -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ receiver p o ∗
      match as_ssize (max_int ssize_t) (payload w o) with
      | Returned _ => runtime w None
      | Raised why => ∃ e pending after, ⌜raise_error why w e pending⌝ ∗
          ⌜release e pending after⌝ ∗ runtime after None
      end }}.
  Proof.
    iIntros "Hclient Hhelper #Hconvert #Hclear #Hoccurred Hp Hw".
    iApply (wp_after_conversion with "Hclient Hconvert Hp Hw").
    iIntros (r) "[Hp Hconverted]".
    destruct (as_ssize (max_int ssize_t) (payload w o)) as [n|why].
    - iDestruct "Hconverted" as "[_ Hw]".
      iPoseProof (wp_clear_and_check with "Hhelper Hclear Hoccurred Hw") as "Hcall".
      iApply (wp_wand with "Hcall").
      iIntros (v) "[$ Hpost]". iDestruct "Hpost" as (after ->) "Hw". by iFrame.
    - iDestruct "Hconverted" as "[_ Herror]". iDestruct "Herror" as (e pending Hwhy) "Hw".
      iPoseProof (wp_clear_and_check with "Hhelper Hclear Hoccurred Hw") as "Hcall".
      iApply (wp_wand with "Hcall").
      iIntros (v) "[$ Hpost]". iDestruct "Hpost" as (after Heffect) "Hw".
      iFrame "Hp". iExists e, pending, after. by iFrame.
  Qed.

  Variable owned_ref : loc -> Exception -> iProp Σ.
  Variable replace_effect : option Exception -> Exception -> World -> World -> Prop.

  Lemma wp_restore_and_check client get occurred set w err :
    fntbl_entry client (impl_client_restore_and_check get occurred set) -∗
    get_raised_spec runtime owned_ref get -∗ set_raised_spec runtime owned_ref replace_effect set -∗
    occurred_spec runtime exception_type occurred -∗ runtime w err -∗
    WP Call (Val client) [] {{ v, ⌜indicator_value exception_type w err v⌝ ∗ runtime w err }}.
  Proof.
    iIntros "Hfn #Hget #Hset #Hoccurred Hw".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_wand with "(Hget Hw)"). iIntros (ref) "[Href Hw]".
    iApply (wp_wand with "(Hset Href Hw)"). iIntros (ignored) "Hpost".
    iDestruct "Hpost" as (after ->) "Hw".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "(Hoccurred Hw)"). iIntros (v) "Hv". by iApply wps_return.
  Qed.
End Clients.
