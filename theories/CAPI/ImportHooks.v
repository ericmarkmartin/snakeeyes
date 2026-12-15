From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ImportCache RelativeNames ImportLevel ImportHooks.
From SnakeEyes.Iris Require Import Contract ImportHooks.
From SnakeEyes.CAPI Require Import Unary Reference ObjectCall AsciiConversion.

Section Hooks.
  Context `{!refinedcG Σ}.
  Context {W A O P E : Type}.
  Variable m : hooks W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition import_api api :=
    import_spec m runtime receiver (object_binding owned (call_ptr api)).

  Definition bytes_api api :=
    bytes_spec m runtime name (object_binding owned (λ p, call_ptr api p.1)).

  Definition no_block_api api :=
    no_block_spec m runtime name (object_binding owned (λ p, call_ptr api p.1)).

  Definition reload_api api :=
    reload_spec m runtime receiver (object_binding owned (call_ptr api)).

  Lemma wp_hook_result api p key w :
    import_api api -∗ receiver p key -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p key ∗ ∃ out after,
      ⌜cache_source m key out⌝ ∗ ⌜import_key_object m key w out after⌝ ∗
      new_ref_result runtime owned out after v }}.
  Proof.
    iIntros "Hapi Hp Hw".
    iPoseProof (run_imported m runtime receiver (object_binding owned (call_ptr api))
      p key w with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & %Hcache & H)".
    iDestruct "H" as (after Hout) "[$ Hw]". iExists out, after. destruct out; by iFrame.
  Qed.

  Lemma wp_warning_error api p raw w :
    (forall x mid, ~ deprecate m w (Returned x) mid) ->
    no_block_api api -∗ name p raw -∗ runtime w None -∗
    WP call_ptr api p.1 {{ v, name p raw ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, ⌜deprecate m w (Raised e) after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hfail) "Hapi Hp Hw".
    iPoseProof (run_warning_error m runtime name
      (object_binding owned (λ p, call_ptr api p.1)) p raw w Hfail with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & H)".
    iDestruct "H" as (e after -> Hwarn) "Hw". iFrame "Href". iExists e, after. by iFrame.
  Qed.
End Hooks.
