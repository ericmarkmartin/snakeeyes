From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace PathConversion PathGraph
  PathCodec PathCases.
From SnakeEyes.Iris Require Import Contract Ownership GraphEdit PathConversion.
From SnakeEyes.CAPI Require Import Unary ObjectCall Reference PathConversion.
From SnakeEyes.Examples.PathConversion Require Import Code Proof.

(* The generated clients run against the Caesium API contracts. Only
   the object graph and which receiver we pass are fixed here. *)
Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable address : nat -> loc.
  Definition reference p x := (⌜p = address x⌝ ∗ root γ x)%I.
  Local Notation state := (edit_state γ PathGraph.heap η).
  Local Notation input := (address receiver).
  Local Notation conversion := (converter_api model state reference reference).
  Local Notation path := (path_api model state reference reference).

  Lemma wp_exact client api w out w' :
    effect_at (PathConversion.resolve model receiver) w out w' ->
    fntbl_entry client (impl_client_path api) -∗ path api -∗
    root γ receiver -∗ state w None -∗
    WP call_ptr client input {{ v, root γ receiver ∗ new_ref_result state reference out w' v }}.
  Proof.
    iIntros (Hexact) "Hfn Hapi Hx Hw".
    iPoseProof (wp_path model state reference reference client api with "Hfn Hapi") as "Hcall".
    iEval (rewrite /path_api /path_spec -object_call_equiv) in "Hcall".
    iPoseProof ("Hcall" $! input receiver w with "[Hx] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "([_ $] & H)". iDestruct "H" as (r after H) "H".
    by apply Hexact in H as [-> ->].
  Qed.

  Lemma wp_first client api k :
    fntbl_entry client (impl_client_path api) -∗ path api -∗
    root γ receiver -∗ state (start k) None -∗
    WP call_ptr client input {{ v, root γ receiver ∗
      new_ref_result state reference (answer k) (reached k) v }}.
  Proof. by apply wp_exact, first_call. Qed.

  Lemma wp_next client api w :
    swapped w = true ->
    fntbl_entry client (impl_client_path api) -∗ path api -∗
    root γ receiver -∗ state w None -∗
    WP call_ptr client input {{ v, root γ receiver ∗
      new_ref_result state reference (Returned new_text) (next w) v }}.
  Proof. intros H. exact (wp_exact _ _ _ _ _ (next_call w H)). Qed.

  Theorem wp_two_calls client api :
    fntbl_entry client (impl_client_path api) -∗ path api -∗
    root γ receiver -∗ state (start StringResult) None -∗
    WP call_ptr client input {{ old,
      WP call_ptr client input {{ fresh, root γ receiver ∗
        optional_ref reference (Some escaped_text) old ∗
        optional_ref reference (Some new_text) fresh ∗
        state (next (reached StringResult)) None }} }}.
  Proof.
    iIntros "#Hfn #Hapi Hx Hw".
    iPoseProof (wp_first client api StringResult with "Hfn Hapi Hx Hw") as "H".
    iApply (wp_wand with "H").
    iIntros (v) "(Hx & Hy & Hw)".
    iPoseProof (wp_next client api (reached StringResult) eq_refl with "Hfn Hapi Hx Hw") as "H".
    iApply (wp_wand with "H").
    iIntros (v') "[Hx [Hz Hw]]". by iFrame.
  Qed.

  Theorem wp_decode client api k :
    input.2 ≠ 0 ->
    fntbl_entry client (impl_client_decode_path api) -∗ conversion TextPath api -∗
    root γ receiver -∗ state (start k) None -∗
    WP call_ptr client input {{ v, root γ receiver ∗
      new_ref_result state reference (PathCases.output TextPath k) (finished TextPath k) v }}.
  Proof.
    iIntros (Hvalid) "Hfn Hapi Hx Hw".
    iPoseProof (wp_decode_path model state reference reference client api input receiver
      (start k) with "Hfn Hapi [Hx] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "((_ & _ & $) & H)".
    iDestruct "H" as (out after H) "H". by apply (converted_call TextPath k) in H as [-> ->].
  Qed.

  Theorem wp_check client api k :
    input.2 ≠ 0 ->
    fntbl_entry client (impl_client_check_path api) -∗ conversion BytesPath api -∗
    root γ receiver -∗ state (start k) None -∗
    WP call_ptr client input {{ v, root γ receiver ∗
      match PathCases.output BytesPath k with
      | Raised e => ⌜val_to_Z v i32 = Some 0⌝ ∗ state (finished BytesPath k) (Some e)
      | Returned y => ⌜val_to_Z v i32 = Some 1 ∧ accepted model BytesPath (finished BytesPath k) y⌝ ∗
          state (PathGraph.free y None (finished BytesPath k)) None
      end }}.
  Proof.
    iIntros (Hvalid) "Hfn Hapi Hx Hw".
    iPoseProof (wp_check_path model state reference reference client api input receiver
      (start k) with "Hfn Hapi [Hx] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "((_ & _ & $) & H)".
    iDestruct "H" as (out after H) "H". apply (converted_call BytesPath k) in H as [-> ->].
    destruct (PathCases.output BytesPath k) as [y|e]; last done.
    iDestruct "H" as "[$ H]". iDestruct "H" as (last H) "Hw".
    change (last = PathGraph.free y None (finished BytesPath k)) in H. by subst.
  Qed.
End Cases.
