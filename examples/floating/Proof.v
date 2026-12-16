From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Floating.
From SnakeEyes.CAPI Require Import Unary Nullary Reference Exception Floating.
From SnakeEyes.CAPI Require Import OptionalObject ScalarRetry.
From SnakeEyes.Examples.Floating Require Import Code.
Local Open Scope string_scope.

Definition extractor op :=
  match op with FloatValue => impl_client_float_value | LongValue => impl_client_long_value
              | RealPart => impl_client_real | ImagPart => impl_client_imag end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E D : Type}.
  Variable model : floating_model W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable decode : val -> option D.
  Variable exception_type : W -> E -> loc.

  Lemma wp_extract op client api :
    fntbl_entry client (extractor op api) -∗ extract_spec model runtime receiver decode op api -∗
    extract_spec model runtime receiver decode op client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Definition probe_post p x w v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜as_double model x w out after⌝ ∗
      let '(_, err) := encode_result id (minus_one model) out in
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err)%I.

  Lemma wp_probe client occurred convert p x w :
    fntbl_entry client (impl_client_float_error occurred convert) -∗
    extract_spec model runtime receiver decode FloatValue convert -∗
    occurred_spec runtime exception_type occurred -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ probe_post p x w }}.
  Proof.
    iIntros "Hfn #Hapi #Hoccurred Hp Hw".
    iPoseProof ("Hapi" with "Hp Hw") as "Hcall".
    iApply (wp_after_unary with "Hfn Hcall"). iIntros (r) "[Hp Hpost]".
    iDestruct "Hpost" as (out after Hout) "Hresult".
    destruct (encode_result id (minus_one model) out) as [d err] eqn:Hencoded.
    iDestruct "Hresult" as "[_ Hw]".
    iApply (wp_wand with "(Hoccurred Hw)"). iIntros (v) "[%Hind Hw]".
    iFrame "Hp". iExists out, after. rewrite Hencoded. by iFrame.
  Qed.

  Corollary wp_minus_one client occurred convert p x w :
    float_payload model w x = Some (minus_one model) ->
    fntbl_entry client (impl_client_float_error occurred convert) -∗
    extract_spec model runtime receiver decode FloatValue convert -∗
    occurred_spec runtime exception_type occurred -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime w None }}.
  Proof.
    iIntros (Hx) "Hfn Hapi Hoccurred Hp Hw".
    iPoseProof (wp_probe with "Hfn Hapi Hoccurred Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as (out after Hout) "Hr".
    unfold as_double in Hout. rewrite Hx in Hout. destruct Hout as [-> ->]. done.
  Qed.

  Lemma wp_imag_retry client api clear occurred dismiss p x w :
    fntbl_entry client (impl_client_imag_retry_error api clear occurred) -∗
    extract_spec model runtime receiver decode ImagPart api -∗
    occurred_spec runtime exception_type occurred -∗
    test_indicator runtime exception_type -∗
    clear_spec runtime dismiss clear -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p
      {{ ScalarRetry.post runtime receiver exception_type (extract model ImagPart) dismiss p x w }}.
  Proof.
    rewrite extract_spec_equiv.
    apply (ScalarRetry.wp_retry runtime receiver exception_type (extract model ImagPart)
      dismiss (λ v out, represents decode v (encode_result id (minus_one model) out).1)
      "receiver" (impl_client_imag_retry_error api clear occurred) client api clear occurred p x w).
    repeat split; reflexivity.
  Qed.

  Lemma wp_parse client api :
    fntbl_entry client (impl_client_float_parse api) -∗ parse_spec model runtime receiver owned_ref api -∗
    parse_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_info client api :
    fntbl_entry client (impl_client_float_info api) -∗ info_spec model runtime owned_ref api -∗
    info_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hw". iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  Definition limit_client which make get :=
    match which with MaxFinite => impl_client_float_max make get
                    | MinNormal => impl_client_long_min get make end.
  Definition constructor_for which : D -> construction D :=
    match which with MaxFinite => BoxFloat | MinNormal => TruncateLong end.

  Lemma wp_limit which client make get w :
    fntbl_entry client (limit_client which make get) -∗ limit_spec model runtime decode which get -∗
    from_double_spec model runtime owned_ref decode (constructor_for which) make -∗ runtime w None -∗
    WP Call (Val client) [] {{ object_post runtime owned_ref
      (build model (constructor_for which (bound model which)) w) }}.
  Proof.
    iIntros "Hfn #Hget #Hmake Hw".
    have Hbody : limit_client which make get = impl_client_float_max make get by destruct which; done.
    rewrite Hbody. iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (wp_limit_calls model runtime owned_ref decode which (constructor_for which)
      get make w with "Hget Hmake Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr". iApply wps_return. done.
  Qed.

  Lemma wp_complex_limits client make hi lo w :
    fntbl_entry client (impl_client_complex_limits make hi lo) -∗
    limit_spec model runtime decode MinNormal lo -∗ limit_spec model runtime decode MaxFinite hi -∗
    complex_spec model runtime owned_ref decode make -∗ runtime w None -∗
    WP Call (Val client) [] {{ object_post runtime owned_ref
      (build model (BoxComplex (bound model MinNormal) (bound model MaxFinite)) w) }}.
  Proof.
    iIntros "Hfn #Hlo #Hhi #Hmake Hw". iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (wp_complex_limits_calls model runtime owned_ref decode lo hi make w
      with "Hlo Hhi Hmake Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (u) "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr". iApply wps_return. done.
  Qed.
End Clients.
