From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Reference Exception.
Local Open Scope string_scope.

(* A client runs an object-returning operation for its effects, releases
   the optional result, then inspects the pending exception. *)
Definition discard_function (occurred target dec : loc) :=
  unary_function "receiver"
    (expr: (Call (Val dec) [@{expr} Call (Val target) [@{expr} use{PtrOp} ("receiver") ] ]) ;
     Return (Call (Val occurred) [@{expr} ]))%E.

Section Discard.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable release : Object -> option Exception -> World -> World -> Prop.
  Variable exception_type : World -> Exception -> loc.
  Variable action : option Object -> option Exception -> World -> Prop.

  Lemma wp_discard client occurred target dec p o :
    fntbl_entry client (discard_function occurred target dec) -∗
    decref_spec runtime owned_ref release dec -∗ occurred_spec runtime exception_type occurred -∗
    WP call_ptr target p {{ v, receiver p o ∗ ∃ item err mid,
      ⌜action item err mid⌝ ∗ optional_ref owned_ref item v ∗ runtime mid err }} -∗
    WP call_ptr client p {{ v, receiver p o ∗ ∃ item err mid after,
      ⌜action item err mid⌝ ∗ ⌜drop_effect release item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros "Hfn #Hdec #Hoccurred Hcall".
    iApply (wp_unary with "Hfn").
    iIntros (frame blocks Hframe) "Harg". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hp Hpost]".
    iDestruct "Hpost" as (item err mid Hnext) "[Href Hw]".
    iApply (wp_wand with "(Hdec Href Hw)"). iIntros (ignored) "Hdrop".
    iDestruct "Hdrop" as (after Hdrop) "Hw".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "(Hoccurred Hw)"). iIntros (v) "[%Htype Hw]".
    iApply wps_return. iSplitL "Harg".
    - iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
    - iFrame "Hp". iExists item, err, mid, after. by iFrame.
  Qed.
End Discard.
