From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Conversion Integral
  IndexedInteger IndexedResult IntegralMethods NumberLong.
Require SnakeEyes.Iris.NumberLong.
From SnakeEyes.CAPI Require Import Unary Reference ObjectCall Conversion.
From SnakeEyes.Runtime Require Import Methods TruncMethod.
From SnakeEyes.CAPI Require Import NumberLong.
From SnakeEyes.Examples.Conversion Require Import Code.

Section Calls.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable p : integral_methods W O E.
  Variable other : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation contract := (long_spec p other runtime receiver owned).
  Local Notation post := (conversion_post runtime receiver owned).
  Local Notation m := (indices p).

  Theorem wp_long_client client api q x w :
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ post q x (number_long p other x w) }}.
  Proof.
    rewrite long_equiv. iIntros "Hfn #Hapi Hq Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply ("Hapi" with "Hq Hw").
  Qed.

  Theorem wp_long_known_client client api q x w out after :
    effect_at (number_long p other x) w out after ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hrun) "Hfn Hapi Hq Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_long_known p other runtime receiver owned api q x w out after Hrun
      with "Hapi Hq Hw").
  Qed.

  Corollary wp_long_int_client client api q x w y after n :
    flags p w x ExactInt = false -> flags p w x HasInt = true ->
    effect_at (invoke_int p x) w (Returned y) after ->
    integer_payload (base m) after y = Some n -> exact_integer (base m) after y ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ optional_ref owned (Some y) v ∗ runtime after None }}.
  Proof.
    intros He Hi Hcall Hn Hy. apply (wp_long_known_client client api q x w (Returned y) after).
    intros out last. rewrite (long_int p other x w He Hi).
    apply (direct_int p x y w n after Hcall Hn Hy).
  Qed.

  Corollary wp_long_local client api q x w old :
    exact_flags p -> acquired_payload m -> preserves_copy m ->
    projects_long p other old x w ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ post q x (convert_call old AsLong x w) }}.
  Proof.
    iIntros (Hflag Ha Hcopy Hproj) "Hfn Hapi Hq Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_long_as p other runtime receiver owned old api q x w Hflag Ha Hcopy Hproj
      with "Hapi Hq Hw").
  Qed.
End Calls.

Section Fallback.
  Context `{!refinedcG Σ} {W Slot E : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable p : integral_methods W Id E.
  Variable warning : method_target Id -> effect W unit E.
  Variable input : Id -> effect W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation m := (indices p).
  Local Notation lookup := (find_special (method_attrs methods) trunc_name).
  Local Notation other := (other_input methods p warning input).
  Local Notation contract := (long_spec p other runtime receiver owned).

  Theorem wp_long_exact_or_parsed client api q x w :
    exact_flags p -> acquired_payload m -> preserves_copy m -> preserves_recovered p ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ ∃ out after,
      ⌜number_long p other x w out after⌝ ∗
      ⌜match out with
        | Returned y => exact_result p after y ∨
          (long_route p x w = OtherInput ∧ lookup w x = None ∧ input x w (Returned y) after)
        | Raised _ => True end⌝ ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hflag Ha Hcopy Hstable) "Hfn Hapi Hq Hw".
    iPoseProof (wp_long_client p other runtime receiver owned client api q x w
      with "Hfn Hapi Hq Hw") as "Hrun".
    iApply (wp_wand with "Hrun").
    iIntros (v) "[$ H]". iDestruct "H" as (out after Hrun) "Hr".
    iExists out, after. iFrame. iSplit; first done. iPureIntro.
    destruct out as [y|e]; last done.
    exact (exact_or_parsed methods p warning input x w y after Hflag Ha Hcopy Hstable Hrun).
  Qed.

  Corollary wp_trunc_client client api q x w d f tmp first ready mid next :
    long_route p x w = OtherInput -> lookup w x = Some d ->
    effect_at (descriptor_value (method_attrs methods) d x) w (Returned f) first ->
    effect_at (warning (Target f None)) first (Returned tt) ready ->
    effect_at (call_function methods f []) ready (Returned tmp) mid ->
    (∀ last, drop_target methods (Target f None) None mid last ↔ last = next) ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ conversion_post runtime receiver owned q x (truncated p tmp next) }}.
  Proof.
    iIntros (Hr Hlookup Hget Hwarn Hcall Hd) "Hfn Hapi Hq Hw".
    iPoseProof (wp_long_client p other runtime receiver owned client api q x w
      with "Hfn Hapi Hq Hw") as "Hrun".
    iApply (wp_wand with "Hrun").
    iIntros (v) "[$ H]". iDestruct "H" as (out after Hrun) "Hv".
    iExists out, after. iFrame. iPureIntro. rewrite (long_other p other x w Hr) in Hrun.
    by apply (validate_after_drop methods p warning input x d f tmp w first ready mid next
      Hlookup Hget Hwarn Hcall Hd).
  Qed.
End Fallback.
