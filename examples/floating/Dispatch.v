From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Conversion Floating IndexedInteger
  FloatMethods NumberFloat.
From SnakeEyes.CAPI Require Import Unary Reference Exception Floating NumberFloat.
From SnakeEyes.Examples.Floating Require Import Code Proof.

Section Conversions.
  Context `{!refinedcG Σ} {W O E D : Type}.
  Variable p : float_methods W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable decode : val -> option D.
  Local Notation fp := (arithmetic p).
  Local Notation drop := (release (indices p)).
  Local Notation contract := (double_spec p runtime receiver decode).
  Local Notation post := (double_result p runtime decode).

  Theorem wp_double_client client api :
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗ contract client.
  Proof.
    rewrite !double_equiv. iIntros "#Hfn #Hapi !>" (q x w) "Hx Hw".
    iApply (wp_forward_ptr with "Hfn"). by iApply ("Hapi" with "Hx Hw").
  Qed.

  Corollary wp_double_abstract client api :
    double_covered p ->
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    extract_spec fp runtime receiver decode FloatValue client.
  Proof.
    iIntros (Hcover) "Hfn Hapi".
    iApply (double_refines p runtime receiver decode client Hcover).
    by iApply (wp_double_client with "Hfn Hapi").
  Qed.

  Theorem wp_known_value client api q x w out after :
    effect_at (number_double p x) w out after ->
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ post out after v }}.
  Proof.
    iIntros (Hknown) "Hfn Hapi Hx Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_double_known p runtime receiver decode api q x w out after Hknown
      with "Hapi Hx Hw").
  Qed.

  (* A float subclass can override __float__ and still expose its
     stored payload without reentry to this particular API. *)
  Corollary wp_direct_value client api q x w d :
    float_payload fp w x = Some d ->
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q
      {{ v, receiver q x ∗ ⌜represents decode v d⌝ ∗ runtime w None }}.
  Proof.
    intros Hp. exact (wp_known_value client api q x w (Returned d) w (double_priority p _ _ _ Hp)).
  Qed.

  Theorem wp_warned_value client api q x w tmp mid ready d after :
    float_payload fp w x = None -> flags p w x HasFloat = true ->
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact p mid tmp = false -> has_float p mid tmp = true ->
    effect_at (warn_float p x tmp) mid (Returned tt) ready ->
    float_payload fp ready tmp = Some d ->
    (forall last, drop tmp None ready last <-> last = after) ->
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q
      {{ v, receiver q x ∗ ⌜represents decode v d⌝ ∗ runtime after None }}.
  Proof.
    intros Hnone Hslot Hi Ht Hsub Hw Hp Hd.
    apply (wp_known_value client api q x w (Returned d) after).
    intros out last. rewrite /number_double /has_float Hnone /convert_double Hslot.
    exact (proj1 (warned_at p _ _ _ _ _ _ _ Hi Ht Hsub Hw Hp Hd) out last).
  Qed.

  Theorem wp_no_number client api q x w e after :
    float_payload fp w x = None ->
    flags p w x HasFloat = false -> flags p w x HasIndex = false ->
    (forall err last, invalid_real p x w err last <-> err = e /\ last = after) ->
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q
      {{ v, receiver q x ∗ ⌜represents decode v (minus_one fp)⌝ ∗ runtime after (Some e) }}.
  Proof.
    intros Hnone Hf Hi Herr. apply (wp_known_value client api q x w (Raised e) after).
    intros out last. rewrite /number_double /has_float Hnone /convert_double Hf Hi. split.
    - intros (err & -> & H). by apply Herr in H as [-> ->].
    - intros [-> ->]. exists e. split; first done. by apply Herr.
  Qed.

  Variable exception_type : W -> E -> loc.

  (* The second C call observes the pending error after cleanup. It
     works for both successful and failing uses of the -1 encoding. *)
  Theorem wp_known_probe client occurred api q x w out after :
    effect_at (number_double p x) w out after ->
    fntbl_entry client (impl_client_float_error occurred api) -∗
    contract api -∗ occurred_spec runtime exception_type occurred -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q
      {{ v, receiver q x ∗ ⌜indicator_value exception_type after (pending out) v⌝ ∗
        runtime after (pending out) }}.
  Proof.
    iIntros (Hknown) "Hfn Hapi #Hoccurred Hx Hw".
    iPoseProof (wp_double_known p runtime receiver decode api q x w out after Hknown
      with "Hapi Hx Hw") as "Hfirst".
    iApply (wp_after_unary with "Hfn Hfirst"). iIntros (v) "[Hx [_ Hw]]".
    iApply (wp_wand with "(Hoccurred Hw)"). iIntros (r) "H". by iFrame.
  Qed.

  Corollary wp_index_minus_one client occurred api q x w tmp mid ready after :
    float_payload fp w x = None -> flags p w x HasFloat = false -> flags p w x HasIndex = true ->
    matching_index p -> effect_at (index (indices p) x) w (Returned (tmp,(-1)%Z)) mid ->
    effect_at (convert_long fp (Some (-1)%Z)) mid (Returned (minus_one fp)) ready ->
    (forall last, drop tmp None ready last <-> last = after) ->
    fntbl_entry client (impl_client_float_error occurred api) -∗
    contract api -∗ occurred_spec runtime exception_type occurred -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q
      {{ v, receiver q x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after None }}.
  Proof.
    intros Hnone Hf Hi Hmatch Hindex Hdouble Hd.
    apply (wp_known_probe client occurred api q x w (Returned (minus_one fp)) after).
    intros out last. rewrite /number_double /has_float Hnone /convert_double Hf Hi.
    rewrite (indexed_value p _ _ _ _ _ _ _ Hmatch Hindex).
    exact (cleanup_at _ drop tmp _ _ _ _ Hdouble Hd out last).
  Qed.
End Conversions.
