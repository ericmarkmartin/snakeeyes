From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls.
From SnakeEyes.Iris Require Import Contract ObjectCall Comparison.
From SnakeEyes.CAPI Require Import Reference Status Binding ObjectCall Calls.

Definition comparison_tag (tag : val) op := val_to_Z tag i32 = Some (comparison_code op).

Definition call_comparison (api : loc) (args : loc * loc * val) : expr :=
  Call (Val api) [Val args.1.1; Val args.1.2; Val args.2].

Section Binding.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable model : comparison_model W O E.

  Definition comparison_binding_spec kind api : iProp Σ :=
    match kind with
    | Rich => generic_rich_spec model runtime receiver comparison_tag
        (object_binding owned_ref (call_comparison api))
    | RichBool => generic_rich_bool_spec model runtime receiver comparison_tag
        (int_binding bool_code (call_comparison api))
    | UnicodeRich => generic_unicode_rich_spec model runtime receiver comparison_tag
        (object_binding owned_ref (call_comparison api))
    end.

  (* The existing contracts and client statements retain exactly their
     ABI values, reference obligations and exception resources. *)
  Theorem comparison_spec_equiv kind api :
    comparison_spec runtime receiver owned_ref model kind api ⊣⊢ comparison_binding_spec kind api.
  Proof.
    destruct kind; iSplit; iIntros "#Hapi !>" (p q i x y op w Htag) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p q i x y op w with "[//] Hp Hq Hw") as "H";
      iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as "(Hp & Hq & Hpost)".
      iEval (rewrite /comparison_post object_post_equiv) in "Hpost".
      iDestruct "Hpost" as (out after Hcall) "Hresult".
      iEval (rewrite -result_reference_equiv) in "Hresult". iDestruct "Hresult" as "[Href Hw]".
      iExists out. iFrame "Href". iExists after. by iFrame.
    - iDestruct "H" as (out) "[Href Hpost]".
      iDestruct "Hpost" as (after Hcall) "([$ $] & Hw)".
      rewrite /comparison_post object_post_equiv. iExists out, after.
      iSplit; first done. rewrite -result_reference_equiv. by iFrame.
    - iDestruct "H" as "(Hp & Hq & Hpost)".
      iDestruct "Hpost" as (out after Hcall) "Hresult".
      iEval (rewrite int_result_equiv) in "Hresult". iDestruct "Hresult" as "[%Hval Hw]".
      iExists out. iSplit; first done. iExists after. by iFrame.
    - iDestruct "H" as (out Hval) "Hpost".
      iDestruct "Hpost" as (after Hcall) "([$ $] & Hw)".
      iExists out, after. iSplit; first done. rewrite int_result_equiv. by iFrame.
    - iDestruct "H" as "(Hp & Hq & Href & Hw)".
      iExists (Returned (unicode_comparison model op x y w)).
      iSplitL "Href"; first done. iExists w. by iFrame.
    - iDestruct "H" as (out) "[Href Hpost]".
      iDestruct "Hpost" as (after [-> ->]) "([$ $] & Hw)". by iFrame.
  Qed.

  Lemma wp_compare_identity api p q i x y op w b :
    comparison_tag i op -> identical model x y = true -> identity_result model op x y = Some b ->
    comparison_spec runtime receiver owned_ref model RichBool api -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP Call (Val api) [Val p; Val q; Val i] {{ v,
      ⌜val_to_Z v i32 = Some (bool_code b)⌝ ∗ receiver p x ∗ receiver q y ∗ runtime w None }}.
  Proof.
    iIntros (Htag Hsame Hid) "Hapi Hp Hq Hw". iEval (rewrite comparison_spec_equiv) in "Hapi".
    iPoseProof (run_identity_comparison model runtime receiver comparison_tag
      (int_binding bool_code (call_comparison api)) p q i x y op w b Htag Hsame Hid
      with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hval) "(-> & $ & $ & $)". done.
  Qed.
End Binding.
