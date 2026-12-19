From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import PointerArray Reference.
From SnakeEyes.CPython Require Import VectorFields VectorDispatchFrame VectorPaths
  VectorDispatch VectorDictFrame VectorDict PrependFrame PrependCopy PrependInvoke Prepend.

Local Open Scope Z_scope.

Section Vector.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : vector_symbols.
  Variable dict : dict_symbols.
  Variable e : pp_symbols.
  Variable t : loc.

  (* A non-null target is selected before the callback. Its field
     permissions are restored before control is transferred. The raw
     count has no offset flag, so the callback cannot use args[-1]. *)
  Definition pp_direct p x a q xs (Φ : val -> iProp Σ) :=
    (∃ fn info, vector_fields p (Some fn) info ∗
      (vector_fields p (Some fn) info -∗ ∀ stack u,
       ⌜val_to_Z u u64 = Some (Z.of_nat (length xs) + 1)%Z⌝ -∗
       pp_tuple a q xs -∗ pointer_array stack 1 (x :: xs) -∗
       WP vector_public (fn_loc fn) p stack u NULL_loc {{ r,
         pointer_array stack 1 (x :: xs) ∗
         ∃ out after, new_ref_result runtime owned out after r ∗
           (new_ref_result runtime owned out after r -∗ Φ r) }}))%I.

  Lemma pp_vector_target p x a q xs Φ :
    vk_entries runtime owned env t dict (pp_invoke e) -∗ pp_direct p x a q xs Φ -∗
    pp_target e t p x a NULL_loc q xs Φ.
  Proof.
    iIntros "Hcode (%fn & %info & Hfields & Hcall)" (stack u Hu) "Htuple Harray".
    iApply (wp__PyObject_VectorcallDictTstate runtime owned env t dict _ _ _ _ _ _
      Hu with "Hcode"). iExists (Some fn), info. iFrame "Hfields".
    iIntros "Hfields". iApply (wp_wand with "(Hcall Hfields [] Htuple Harray)"); first done.
    iIntros (r) "[Harray Hanswer]".
    iDestruct "Hanswer" as (out after) "[Hresult Hfinish]".
    iDestruct (result_is_pointer with "Hresult") as %Hr.
    iExists out,after. iFrame "Hresult". iIntros "Hresult".
    iSplit; first done. iFrame "Harray". by iApply "Hfinish".
  Qed.

  Theorem wp_prepend_vector api size p x a q xs Φ :
    (length xs ≤ 4)%nat ->
    pp_entries e api size -∗ vk_entries runtime owned env t dict (pp_invoke e) -∗
    pp_tuple a q xs -∗ pp_direct p x a q xs Φ -∗
    WP pp_call api t p x a NULL_loc {{ Φ }}.
  Proof.
    iIntros (Hlen) "Hpack Hdict Htuple Hcall".
    iApply (wp_prepend_small _ _ _ _ _ _ _ _ _ _ _ Hlen with "Hpack Htuple").
    by iApply (pp_vector_target with "Hdict Hcall").
  Qed.
End Vector.
