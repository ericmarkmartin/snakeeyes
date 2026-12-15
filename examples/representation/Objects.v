From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Representation MethodRender RenderOverride.
From SnakeEyes.Iris Require Import Contract Keyed ReuseInput.
From SnakeEyes.CAPI Require Import Unary Binary Reference Binding ObjectCall Keyed Representation.
From SnakeEyes.Examples.Representation Require Import Code Proof.

Section Objects.
  Context `{!refinedcG Σ}.
  Variable runtime : render_world -> option render_failure -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.

  (* Binding raises after replacing the method. Repr and ASCII return
     the default text. Str and Bytes preserve the raised exception. *)
  Lemma wp_first_render op m client api p :
    fntbl_entry client (render_client op api) -∗
    render_spec replacement_model runtime receiver owned op api -∗
    live_argument receiver p (Some 4%nat) -∗ runtime (start m) None -∗
    WP call_ptr client p {{ v, live_argument receiver p (Some 4%nat) ∗
      new_ref_result runtime owned (first_answer op) (first_world op m) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_render _ _ _ _ op with "Hfn Hapi") as "Hclient".
    iEval (rewrite render_spec_equiv) in "Hclient".
    iPoseProof (run_unary_known runtime (live_argument receiver)
      (render replacement_model op) (object_binding owned (call_ptr client))
      p (Some 4%nat) (start m) (first_answer op) (first_world op m)
      (λ out after, proj1 (first_operation op m out after)) with "Hclient Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href (-> & $ & Hw)]".
    destruct op; by iFrame.
  Qed.

  Lemma wp_first_format m client api p :
    fntbl_entry client (impl_client_format api) -∗
    format_spec replacement_model runtime receiver owned api -∗
    receiver p 4%nat -∗ runtime (start m) None -∗
    WP call_pair client p NULL_loc {{ v, receiver p 4%nat ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (emit (start m) ReplaceThenRaise) (Some LookupError) }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_format _ _ _ _ with "Hfn Hapi") as "Hclient".
    iEval (rewrite format_spec_equiv) in "Hclient".
    iPoseProof (run_keyed runtime receiver (live_argument receiver) (λ _ _ _, True%type)
      (format_call replacement_model) (object_binding owned (key_expr client))
      p NULL_loc 4%nat None (start m) (λ out, ⌜out = Raised LookupError⌝ ∗ receiver p 4%nat ∗
        runtime (emit (start m) ReplaceThenRaise) (Some LookupError))%I
      I with "Hclient Hp [] Hw []") as "H"; first done.
    { iIntros (out after Hstep) "Hp _ Hw". apply first_format in Hstep as [-> ->]. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href (-> & $ & $)]". done.
  Qed.

  (* The same C body covers success, a thrown exception and an invalid
     answer. Each path releases the first reference exactly once after
     the second operation, with its pending error if any. *)
  Lemma wp_installed_repr m client api drop p :
    fntbl_entry client (impl_client_repr_twice api drop) -∗
    render_spec replacement_model runtime receiver owned Repr api -∗
    decref_spec runtime owned (release_answer replacement) drop -∗
    owned_test owned wp_if_precond -∗
    live_argument receiver p (Some 4%nat) -∗ runtime (start m) None -∗
    WP call_ptr client p {{ v, live_argument receiver p (Some 4%nat) ∗
      new_ref_result runtime owned (second_answer m) (final_world m) v }}.
  Proof.
    iIntros "Hfn Hapi Hdrop Htest Hp Hw".
    iPoseProof (wp_repr_twice _ _ _ _ _ client api drop p (Some 4%nat) (start m)
      with "Hfn Hapi Hdrop Htest Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hresult".
    by apply (repr_twice m) in Hstep as [-> ->].
  Qed.
End Objects.
