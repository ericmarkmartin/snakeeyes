From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceIndex.
Require SnakeEyes.Iris.Sequence.
From SnakeEyes.CAPI Require Import Indexed Ternary Reference Status Ssize Binding ObjectCall Keyed.

Section Sequence.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : sequence_model World Object Exception (max_int ssize_t).
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition sequence_read_post p o w n v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜sequence_read model o w n out after⌝ ∗
      new_ref_result runtime owned_ref out after v)%I.

  Definition sequence_get_spec (api : loc) : iProp Σ :=
    (□ ∀ p i o w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_index api p i {{ sequence_read_post p o w n }})%I.

  Definition sequence_write_post value p o w n v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜sequence_write model value o w n out after⌝ ∗
      int_result runtime status_code out after v)%I.

  Definition sequence_set_spec (api : loc) : iProp Σ :=
    (□ ∀ p i q o value w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗
      receiver p o -∗ receiver q value -∗ runtime w None -∗
      WP call_three api p i q {{ v, receiver q value ∗ sequence_write_post (Some value) p o w n v }})%I.

  Definition sequence_delete_spec (api : loc) : iProp Σ :=
    (□ ∀ p i o w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_index api p i {{ sequence_write_post None p o w n }})%I.

  Definition index_call api (a : loc * val) := call_index api a.1 a.2.
  Definition assign_index_call api (a : loc * val * loc) := call_three api a.1.1 a.1.2 a.2.

  Theorem sequence_get_spec_equiv api :
    sequence_get_spec api ⊣⊢ Iris.Sequence.get_spec runtime receiver index_value model
      (object_binding owned_ref (index_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i x w n Hi) "Hp Hw";
      iPoseProof ("Hapi" $! p i x w n with "[//] Hp Hw") as "H".
    - by rewrite -object_resources_equiv.
    - by iEval (rewrite -object_resources_equiv) in "H".
  Qed.

  Theorem sequence_delete_spec_equiv api :
    sequence_delete_spec api ⊣⊢ Iris.Sequence.delete_spec runtime receiver index_value model
      (int_binding status_code (index_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i x w n Hi) "Hp Hw";
      iPoseProof ("Hapi" $! p i x w n with "[//] Hp Hw") as "H".
    - by rewrite -int_effect_equiv.
    - by iEval (rewrite -int_effect_equiv) in "H".
  Qed.

  Theorem sequence_set_spec_equiv api :
    sequence_set_spec api ⊣⊢ Iris.Sequence.set_spec runtime receiver index_value model
      (int_binding status_code (assign_index_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i q x y w n Hi) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p i q x y w n with "[//] Hp Hq Hw") as "H".
    - rewrite -int_effect_equiv. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -int_effect_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma wp_get_known api p i x w n result mid :
    index_value i n -> has_action model Fetch w x = true ->
    known_adjustment model x w n result mid ->
    sequence_get_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_index api p i {{ v, receiver p x ∗
      object_post runtime owned_ref (dispatch x (read_item model) result mid) v }}.
  Proof.
    iIntros (Hi Hslot Hindex) "Hapi Hp Hw".
    iEval (rewrite sequence_get_spec_equiv) in "Hapi".
    iPoseProof (Iris.Sequence.run_get_known runtime receiver index_value model
      (object_binding owned_ref (index_call api)) p i x w n result mid Hi Hslot Hindex
      with "Hapi Hp Hw") as "H". by iEval (rewrite -object_resources_equiv) in "H".
  Qed.

  Lemma wp_set_known api p i q x y w n result mid :
    index_value i n -> has_action model Assign w x = true ->
    known_adjustment model x w n result mid ->
    sequence_set_spec api -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_three api p i q {{ v, (receiver q y ∗ receiver p x) ∗
      status_post runtime (dispatch x (write_item model (Some y)) result mid) v }}.
  Proof.
    iIntros (Hi Hslot Hindex) "Hapi Hp Hq Hw".
    iEval (rewrite sequence_set_spec_equiv) in "Hapi".
    iPoseProof (Iris.Sequence.run_set_known runtime receiver index_value model
      (int_binding status_code (assign_index_call api)) p i q x y w n result mid Hi Hslot Hindex
      with "Hapi Hp Hq Hw") as "H". by iEval (rewrite -int_effect_equiv) in "H".
  Qed.

  Lemma wp_delete_known api p i x w n result mid :
    index_value i n -> has_action model Delete w x = true ->
    known_adjustment model x w n result mid ->
    sequence_delete_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_index api p i {{ v, receiver p x ∗
      status_post runtime (dispatch x (write_item model None) result mid) v }}.
  Proof.
    iIntros (Hi Hslot Hindex) "Hapi Hp Hw".
    iEval (rewrite sequence_delete_spec_equiv) in "Hapi".
    iPoseProof (Iris.Sequence.run_delete_known runtime receiver index_value model
      (int_binding status_code (index_call api)) p i x w n result mid Hi Hslot Hindex
      with "Hapi Hp Hw") as "H". by iEval (rewrite -int_effect_equiv) in "H".
  Qed.
End Sequence.

From SnakeEyes.Runtime Require Import Sequence Operators.
From SnakeEyes.CAPI Require Import Binary CString.

Section Combine.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : sequence_ops W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition sequence_result p x (action : api_result O E -> W -> Prop) v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜action out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition concat_spec how (api : loc) : iProp Σ :=
    (□ ∀ p q x y w, receiver p x -∗ receiver q y -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver q y ∗
        sequence_result p x (combine_sequence model how x (ConcatWith y) w) v }})%I.

  Definition repeat_spec how (api : loc) : iProp Σ :=
    (□ ∀ p i x n w, ⌜val_to_Z i ssize_t = Some n⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_index api p i {{ sequence_result p x (combine_sequence model how x (RepeatBy n) w) }})%I.

  Definition fast_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x msg w, receiver p x -∗ cstring q msg -∗ runtime w None -∗
      WP call_pair api p q {{ v, cstring q msg ∗ sequence_result p x (fast model x msg w) v }})%I.

  Theorem concat_spec_equiv how api :
    concat_spec how api ⊣⊢ Iris.Sequence.concat_spec runtime receiver model how
      (object_binding owned_ref (key_expr api)).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p q x y w _) "Hp Hq Hw". rewrite -object_resources_equiv.
      iApply (wp_wand with "(Hapi Hp Hq Hw)"). iIntros (v) "($ & $ & $)".
    - iIntros "#Hapi !>" (p q x y w) "Hp Hq Hw".
      iPoseProof ("Hapi" with "[//] Hp Hq Hw") as "H".
      iEval (rewrite -object_resources_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Theorem repeat_spec_equiv how api :
    repeat_spec how api ⊣⊢ Iris.Sequence.repeat_spec runtime receiver index_value model how
      (object_binding owned_ref (index_call api)).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p i x w n Hi) "Hp Hw". rewrite -object_resources_equiv.
      by iApply ("Hapi" $! p i x n w with "[//] Hp Hw").
    - iIntros "#Hapi !>" (p i x n w Hi) "Hp Hw".
      iPoseProof ("Hapi" $! p i x w n with "[//] Hp Hw") as "H".
      by iEval (rewrite -object_resources_equiv) in "H".
  Qed.

  Theorem fast_spec_equiv api :
    fast_spec api ⊣⊢ Iris.Sequence.fast_spec runtime receiver model cstring
      (object_binding owned_ref (key_expr api)).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p q x msg w _) "Hp Hq Hw". rewrite -object_resources_equiv.
      iApply (wp_wand with "(Hapi Hp Hq Hw)"). iIntros (v) "($ & $ & $)".
    - iIntros "#Hapi !>" (p q x msg w) "Hp Hq Hw".
      iPoseProof ("Hapi" with "[//] Hp Hq Hw") as "H".
      iEval (rewrite -object_resources_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma wp_fast_exact api p q x msg w :
    fast_input model w x = true -> fast_spec api -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair api p q {{ v, cstring q msg ∗ receiver p x ∗
      optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hexact) "Hapi Hp Hq Hw". iEval (rewrite fast_spec_equiv) in "Hapi".
    iPoseProof (Iris.Sequence.run_fast_exact runtime receiver model cstring
      (object_binding owned_ref (key_expr api)) p q x msg w Hexact with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & %Heq & $ & $ & $)". subst out.
    by rewrite optional_ref_equiv.
  Qed.
End Combine.
