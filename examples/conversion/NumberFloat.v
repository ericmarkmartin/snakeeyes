From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Conversion Floating IndexedInteger
  FloatMethods NumberFloat DoubleConversion DecimalSurface DecimalChars FloatInput FloatToken FloatText.
From SnakeEyes.CAPI Require Import Unary Reference Conversion NumberFloat.
From SnakeEyes.Examples.Conversion Require Import Code.

Section Conversions.
  Context `{!refinedcG Σ} {W O E D : Type}.
  Variable p : float_methods W O E D.
  Variable parse : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation fp := (arithmetic p).
  Local Notation drop := (release (indices p)).
  Local Notation contract := (float_spec p parse runtime receiver owned).
  Local Notation post := (conversion_post runtime receiver owned).

  Theorem wp_num_float client api :
    fntbl_entry client (impl_client_float api) -∗ contract api -∗ contract client.
  Proof.
    rewrite !float_equiv. iIntros "#Hfn #Hapi !>" (q x w) "Hx Hw".
    iApply (wp_forward_ptr with "Hfn"). by iApply ("Hapi" with "Hx Hw").
  Qed.

  Corollary wp_num_float_abstract old client api :
    exact_payload p -> exact_boxes p -> exact_inputs p parse ->
    (∀ x w, projects_float p parse old x w) ->
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    conversion_spec old runtime receiver owned AsFloat client.
  Proof.
    iIntros (Hp Hb Hi Hcov) "Hfn Hapi".
    iApply (float_refines p parse runtime receiver owned old client Hp Hb Hi Hcov).
    by iApply (wp_num_float with "Hfn Hapi").
  Qed.

  Theorem wp_known_client client api q x w out after :
    effect_at (number_float p parse x) w out after ->
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hknown) "Hfn Hapi Hx Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_float_known p parse runtime receiver owned api q x w out after Hknown
      with "Hapi Hx Hw").
  Qed.

  Corollary wp_exact_identity client api q x w :
    exact p w x = true ->
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ optional_ref owned (Some x) v ∗ runtime w None }}.
  Proof.
    intros He. exact (wp_known_client client api q x w (Returned x) w
      (exact_identity p parse x w He)).
  Qed.

  (* Even a receiver that already has a float payload goes through an
     effective __float__ slot when it is a strict subclass. The method
     can return an altogether different exact float by identity. *)
  Theorem wp_override client api q x w y after :
    exact p w x = false -> flags p w x HasFloat = true ->
    effect_at (invoke_float p x) w (Returned y) after -> exact p after y = true ->
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ optional_ref owned (Some y) v ∗ runtime after None }}.
  Proof.
    intros He Hslot Hi Hy. apply (wp_known_client client api q x w (Returned y) after).
    intros out last. rewrite (float_priority p parse x w He Hslot).
    exact (exact_slot p x y w after Hi Hy out last).
  Qed.

  Theorem wp_box_after_drop client api q x w tmp mid ready d next :
    exact p w x = false -> flags p w x HasFloat = true ->
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact p mid tmp = false -> has_float p mid tmp = true ->
    effect_at (warn_float p x tmp) mid (Returned tt) ready ->
    float_payload fp ready tmp = Some d ->
    (forall last, drop tmp None ready last <-> last = next) ->
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ post q x (FloatMethods.boxed p d next) }}.
  Proof.
    rewrite float_equiv. iIntros (He Hslot Hi Ht Hsub Hw Hp Hd) "Hfn #Hapi Hx Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply (wp_wand with "(Hapi Hx Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hr". iExists out,after. iFrame.
    rewrite (float_priority p parse x w He Hslot) in Hstep.
    iPureIntro. apply (proj2 (warned_at p _ _ _ _ _ _ _ Hi Ht Hsub Hw Hp Hd)).
    exact Hstep.
  Qed.

  Corollary wp_warning_raised client api q x w tmp mid e ready after :
    exact p w x = false -> flags p w x HasFloat = true ->
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact p mid tmp = false -> has_float p mid tmp = true ->
    effect_at (warn_float p x tmp) mid (Raised e) ready ->
    (forall last, drop tmp (Some e) ready last <-> last = after) ->
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q
      {{ v, receiver q x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after (Some e) }}.
  Proof.
    intros He Hslot Hi Ht Hsub Hw Hd. apply (wp_known_client client api q x w (Raised e) after).
    intros out last. rewrite (float_priority p parse x w He Hslot).
    apply (proj1 (warning_failed p _ _ _ _ _ _ _ Hi Ht Hsub Hw Hd)).
  Qed.

  Theorem wp_index_error client api q x w tmp n mid e ready after :
    route p x w = IndexMethod -> matching_index p ->
    effect_at (index (indices p) x) w (Returned (tmp,n)) mid ->
    effect_at (convert_long fp (Some n)) mid (Raised e) ready ->
    (forall last, drop tmp (Some e) ready last <-> last = after) ->
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q
      {{ v, receiver q x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after (Some e) }}.
  Proof.
    intros Hr Hmatch Hi Hoverflow Hd.
    have Herr : effect_at (index_double p x) w (Raised e) after.
    { intros out last. rewrite (indexed_value p x w tmp n mid out last Hmatch Hi).
      exact (cleanup_at _ drop tmp _ _ _ _ Hoverflow Hd out last). }
    apply (wp_known_client client api q x w (Raised e) after).
    intros out last. rewrite (index_route p parse x w Hr).
    exact (chain_error_at _ _ _ _ _ Herr out last).
  Qed.
End Conversions.

Section Text.
  Context `{!refinedcG Σ} {W O E D R : Type}.
  Variable p : float_methods W O E D.
  Variable m : float_input W O E D R.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation fp := (arithmetic p).
  Local Notation backend := (numbers (scalar m)).
  Local Notation contract := (float_spec p (read_float m) runtime receiver owned).

  Theorem wp_parse_known client api q x w ascii data d :
    fp = floats backend -> route p x w = OtherInput -> float_payload fp w x = None ->
    stable (scalar m) -> text_stable m -> shape (surface_of m w x) = Some (ascii,data) ->
    spelling backend (digits ascii data) d ->
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ ∃ out after,
      ⌜read_float m x w out after⌝ ∗
      ⌜match out with Returned y => float_payload fp after y = Some d | Raised _ => True end⌝ ∗
      new_ref_result runtime owned out after v }}.
  Proof.
    rewrite float_equiv.
    iIntros (Hfp Hr Hnone Hfree Hd Hk Hs) "Hfn #Hapi Hx Hw". iApply (wp_forward_ptr with "Hfn").
    iApply (wp_wand with "(Hapi Hx Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hr".
    rewrite (proj1 (parse_route p (read_float m) x w Hr Hnone)) in Hstep.
    iExists out,after. iFrame. iSplit; first done. iPureIntro.
    destruct out as [y|e]; last done. rewrite Hfp.
    exact (sized_known m _ _ _ _ _ _ _ Hfree Hd Hk Hs Hstep).
  Qed.
End Text.
