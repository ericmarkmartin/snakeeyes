From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import Reference PointerArray VectorArray VectorCall VectorCount.
From SnakeEyes.CPython Require Import VectorDispatchFrame VectorBridge VectorOneFrame BoundArguments.

Local Open Scope Z_scope.

Section Arrays.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.

  (* malloc leaves the word immediately before the array uninitialized.
     Preserve those exact bytes. No permission to interpret them as a
     pointer or to dereference a saved object follows from this loan. *)
  Definition kw_array array names q bytes (arg : expanded_args Id) :=
    (live_argument receiver names (Some arg.1) ∗
      bc_refs receiver address (vector_values arg.2) ∗
      oa_scratch (array offset{void*}ₗ (-1)) bytes ∗
      pointer_array array q (address <$> vector_values arg.2))%I.

  Definition kw_callback (fn : addr) p f w arg array names q bytes :=
    (∀ u, ⌜val_to_Z u size_t = Some (encode_count (positional_count arg.2) true)⌝ -∗
       receiver p f -∗ kw_array array names q bytes arg -∗ runtime w None -∗
       WP vector_public (fn_loc fn) p array u names {{ v,
         receiver p f ∗ kw_array array names q bytes arg ∗
         object_post runtime owned (expanded_vector m f arg.2 w) v }})%I.

  (* For a pointer-valued prefix this agrees with the existing
     vector-frame contract. No initialized prefix is required below. *)
  Lemma kw_pointer_frame array names q old arg u :
    (q ≤ 1)%Qp -> Z.of_nat (positional_count arg.2) < offset_bit ->
    val_to_Z u size_t = Some (encode_count (positional_count arg.2) true) ->
    arguments receiver address FunctionEntry (VectorFrame array u names q (Some old))
      (Some arg.1) arg.2 ⊣⊢ kw_array array names q (val_of_loc old) arg.
  Proof.
    intros Hq Hlen Hu.
    rewrite /arguments /kw_array /bc_refs /oa_scratch /cells /before /=.
    iSplit.
    - iIntros "(_ & $ & $ & (%Hl & Hcell & _) & $)". iFrame.
      iPureIntro. split; first done. apply val_of_loc_n_length.
    - iIntros "($ & $ & (%Hl & _ & Hcell) & $)". iFrame.
      iSplit; last by iFrame. iPureIntro. by repeat split.
  Qed.

  Lemma kw_pointer_callback resolve fn p f w arg array names q old :
    resolve w f = Some fn -> expanded_ready m w arg ->
    (q ≤ 1)%Qp -> Z.of_nat (positional_count arg.2) < offset_bit ->
    vector_callbacks m runtime receiver owned address resolve -∗
    kw_callback fn p f w arg array names q (val_of_loc old).
  Proof.
    iIntros (Hresolve [_ Hvalid] Hq Hlen) "#Hcall". iIntros (u Hu) "Hp Hargs Hw".
    iEval (rewrite -(kw_pointer_frame _ _ _ _ _ _ Hq Hlen Hu)) in "Hargs".
    iApply (wp_wand with "(Hcall [] [] Hp Hargs Hw)"); first done.
    { by iPureIntro; split. }
    iIntros (v) "(Hp & Hargs & Hpost)".
    rewrite -(kw_pointer_frame _ _ _ _ _ _ Hq Hlen Hu). by iFrame.
  Qed.
End Arrays.
