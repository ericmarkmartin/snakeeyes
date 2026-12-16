From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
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

  (* The postcondition for the inner call supplies an update. Apply
     it once decref has returned, using the actual release transition,
     before querying the indicator. This can account for retirement
     or reentry without extending the lifetime of the returned object. *)
  Lemma wp_discard_at client occurred target dec p
      (updated : option Object -> option Exception -> World -> World -> iProp Σ) :
    fntbl_entry client (discard_function occurred target dec) -∗
    decref_spec runtime owned_ref release dec -∗ occurred_spec runtime exception_type occurred -∗
    WP call_ptr target p {{ v, ∃ item err mid,
      ⌜action item err mid⌝ ∗ optional_ref owned_ref item v ∗ runtime mid err ∗
      (∀ after, ⌜drop_effect release item err mid after⌝ ==∗ updated item err mid after) }} -∗
    WP call_ptr client p {{ v, ∃ item err mid after,
      ⌜action item err mid⌝ ∗ ⌜drop_effect release item err mid after⌝ ∗
      updated item err mid after ∗ ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros "Hfn #Hdec #Hoccurred Hcall".
    iApply (wp_unary with "Hfn").
    iIntros (frame blocks Hframe) "Harg". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hpost".
    iDestruct "Hpost" as (item err mid Hnext) "(Href & Hw & Hstep)".
    iApply (wp_wand with "(Hdec Href Hw)"). iIntros (ignored) "Hdrop".
    iDestruct "Hdrop" as (after Hdrop) "Hw".
    iMod ("Hstep" $! after with "[//]") as "Hp".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "(Hoccurred Hw)"). iIntros (v) "[%Htype Hw]".
    iApply wps_return. iSplitL "Harg".
    - iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
    - iExists item, err, mid, after. by iFrame.
  Qed.

  (* The outer argument can be a string loan or any other resource,
     independently of the object type returned by the callee. *)
  Lemma wp_discard_input client occurred target dec p (input : iProp Σ) :
    fntbl_entry client (discard_function occurred target dec) -∗
    decref_spec runtime owned_ref release dec -∗ occurred_spec runtime exception_type occurred -∗
    WP call_ptr target p {{ v, input ∗ ∃ item err mid,
      ⌜action item err mid⌝ ∗ optional_ref owned_ref item v ∗ runtime mid err }} -∗
    WP call_ptr client p {{ v, input ∗ ∃ item err mid after,
      ⌜action item err mid⌝ ∗ ⌜drop_effect release item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros "Hfn Hdec Hoccurred Hcall".
    iPoseProof (wp_discard_at client occurred target dec p (λ _ _ _ _,input)
      with "Hfn Hdec Hoccurred [Hcall]") as "H".
    - iApply (wp_wand with "Hcall"). iIntros (v) "[Hp H]".
      iDestruct "H" as (item err mid Hnext) "[Href Hw]".
      iExists item,err,mid. iFrame. iSplit; first done. by iIntros (?) "_".
    - iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (item err mid after Hnext Hdrop) "($ & %Hi & Hw)".
      iExists item,err,mid,after. by iFrame.
  Qed.  Lemma wp_discard client occurred target dec p o :
    fntbl_entry client (discard_function occurred target dec) -∗
    decref_spec runtime owned_ref release dec -∗ occurred_spec runtime exception_type occurred -∗
    WP call_ptr target p {{ v, receiver p o ∗ ∃ item err mid,
      ⌜action item err mid⌝ ∗ optional_ref owned_ref item v ∗ runtime mid err }} -∗
    WP call_ptr client p {{ v, receiver p o ∗ ∃ item err mid after,
      ⌜action item err mid⌝ ∗ ⌜drop_effect release item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof. apply (wp_discard_input _ _ _ _ p (receiver p o)). Qed.

End Discard.

Section ObjectDiscard.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable owned_ref : loc -> Object -> iProp Σ.
  Variable release : Object -> option Exception -> World -> World -> Prop.
  Variable exception_type : World -> Exception -> loc.

  (* For a conventional object API, closing a successful result is
     the only further effect. A null return preserves the pending error. *)
  Lemma wp_discard_object client occurred target dec p (input : iProp Σ)
      (reply : api_result Object Exception -> World -> Prop) :
    fntbl_entry client (discard_function occurred target dec) -∗
    decref_spec runtime owned_ref release dec -∗ occurred_spec runtime exception_type occurred -∗
    WP call_ptr target p {{ v, input ∗ object_post runtime owned_ref reply v }} -∗
    WP call_ptr client p {{ v, input ∗ ∃ out after,
      ⌜∃ mid, reply out mid ∧
        match out with Returned x => release x None mid after | Raised _ => after = mid end⌝ ∗
      ⌜indicator_value exception_type after (pending out) v⌝ ∗ runtime after (pending out) }}.
  Proof.
    iIntros "Hfn Hdec Hoccurred Hcall".
    set seen := (λ item err mid, ∃ out, reply out mid ∧ err = pending out ∧
      item = match out with Returned x => Some x | Raised _ => None end).
    iPoseProof (wp_discard_input runtime owned_ref release exception_type seen
      client occurred target dec p input with "Hfn Hdec Hoccurred [Hcall]") as "H".
    - iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
      iDestruct "H" as ([x|e] mid Hstep) "[Hr Hw]".
      + iExists (Some x),None,mid. iFrame. iPureIntro. by exists (Returned x).
      + iExists None,(Some e),mid. iFrame. iPureIntro. by exists (Raised e).
    - iApply (wp_wand with "H"). iIntros (v) "[$ H]".
      iDestruct "H" as (item err mid after (out & Hstep & -> & ->) Hd Hi) "Hw".
      iExists out,after. iFrame. iSplit; last done. iPureIntro. exists mid.
      split; first done. by destruct out.
  Qed.
End ObjectDiscard.
