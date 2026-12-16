From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Conversion Integral LongConversion
  IntegralMethods Methods TruncMethod NumberLong LongInput LongCheck DecimalChars LongText.
From SnakeEyes.CAPI Require Import Unary Reference Conversion NumberLong.
From SnakeEyes.Examples.Conversion Require Import Code NumberLong.
Import ListNotations.
Local Open Scope Z_scope.

Section Sized.
  Context `{!refinedcG Σ} {W Slot E : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable p : integral_methods W Id E.
  Variable warning : method_target Id -> effect W unit E.
  Variable m : text_input W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation lookup := (find_special (method_attrs methods) trunc_name).
  Local Notation other := (other_input methods p warning (read_decimal m)).
  Local Notation contract := (long_spec p other runtime receiver owned).
  Local Notation ints := (integers (parser (reader m))).

  Lemma wp_sized_client client api q x w :
    long_route p x w = OtherInput -> lookup w x = None ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ conversion_post runtime receiver owned q x (read_decimal m x w) }}.
  Proof.
    intros Hr Hnone. rewrite -(parse_when_absent methods p warning (read_decimal m) x w Hnone).
    rewrite -(long_other p other x w Hr). apply wp_long_client.
  Qed.

  Theorem wp_embedded_zero client api q x w ascii data :
    long_route p x w = OtherInput -> lookup w x = None ->
    shape (view m w x) = Some (ascii,data) -> In 0 data ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ ∃ e after,
      ⌜read_decimal m x w (Raised e) after⌝ ∗ new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    iIntros (Hr Hnone Hshape Hz) "Hfn Hapi Hq Hw".
    iPoseProof (wp_sized_client client api q x w Hr Hnone with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". iDestruct "H" as (out after Hstep) "Hv".
    destruct (embedded_zero m _ _ _ _ _ _ Hshape Hz Hstep) as [e ->].
    iExists e, after. by iFrame.
  Qed.

  Theorem wp_decimal_client client api q x w ascii data n :
    long_route p x w = OtherInput -> lookup w x = None ->
    shape (view m w x) = Some (ascii,data) -> Z.of_nat (length data) <= 6000 ->
    preserves m x w -> LongLiteral.evaluate 10 (digits ascii data) = Some n ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ ∃ out after,
      ⌜read_decimal m x w out after⌝ ∗
      ⌜match out with
        | Returned y => exact_integer ints after y ∧ integer_payload ints after y = Some n
        | Raised _ => True end⌝ ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hr Hnone Hshape Hlen Hstable Hn) "Hfn Hapi Hq Hw".
    iPoseProof (wp_sized_client client api q x w Hr Hnone with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". iDestruct "H" as (out after Hstep) "Hv".
    iExists out, after. iFrame. iSplit; first done. iPureIntro.
    destruct out as [y|e]; last done.
    destruct (short_decimal m _ _ _ _ _ _ Hshape Hlen Hstable Hstep)
      as [Hex (found & Hy & Hval)]. by rewrite Hn in Hval; injection Hval as ->.
  Qed.

  Corollary wp_mixed_decimal client api q x w :
    long_route p x w = OtherInput -> lookup w x = None ->
    view m w x = Characters false [8195;45;1636;95;65298;160] -> preserves m x w ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ ∃ out after,
      ⌜read_decimal m x w out after⌝ ∗
      ⌜match out with
        | Returned y => exact_integer ints after y ∧ integer_payload ints after y = Some (-42)
        | Raised _ => True end⌝ ∗ new_ref_result runtime owned out after v }}.
  Proof.
    intros Hr Hnone Hk Hstable.
    apply (wp_decimal_client client api q x w false [8195;45;1636;95;65298;160] (-42));
      try done. by rewrite Hk.
  Qed.

  (* A helper result from an embedded-zero prefix can be an integer
     subclass. Its release can affect the following diagnostic. *)
  Theorem wp_partial_drop client api q x w data tmp mid :
    long_route p x w = OtherInput -> lookup w x = None ->
    view m w x = Characters true data -> In 0 data ->
    (∀ r pos ready, from_string (parser (reader m)) (Runtime.LongInput.prefix data) 10 w r ready pos ↔
      r = Returned tmp ∧ pos = Some (length (Runtime.LongInput.prefix data)) ∧ ready = mid) ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ ∃ ready last e after,
      ⌜release (parser (reader m)) x None mid ready⌝ ∗
      ⌜release (parser (reader m)) tmp None ready last⌝ ∗
      ⌜diagnose (reader m) (InvalidText x) None last e after⌝ ∗
      new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    iIntros (Hr Hnone Hk Hz Hp) "Hfn Hapi Hq Hw".
    iPoseProof (wp_sized_client client api q x w Hr Hnone with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". iDestruct "H" as (out after Hstep) "Hv".
    apply (ascii_source m x data w out after Hk) in Hstep.
    apply (partial_success (reader m) (Transformed x x) data w tmp mid out after Hz Hp)
      in Hstep as (ready & last & e & Hinput & Hdrop & Hreport & ->).
    iExists ready, last, e, after. by iFrame.
  Qed.
End Sized.
