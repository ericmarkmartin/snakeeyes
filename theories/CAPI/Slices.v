From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices.
Require SnakeEyes.Iris.Slices.
From SnakeEyes.CAPI Require Import Ternary Reference Status Sequence Ssize Binding ObjectCall Keyed.

Definition slice_args (p : loc) (i j : val) := [val_of_loc p; i; j].
Definition slice_set_args p i j (q : loc) := slice_args p i j ++ [val_of_loc q].

Section Slices.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : slice_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition slice_new_post p q r start stop step w v : iProp Σ :=
    (live_argument receiver p start ∗ live_argument receiver q stop ∗ live_argument receiver r step ∗
      ∃ out after, ⌜create model start stop step w out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition slice_new_spec (api : loc) : iProp Σ :=
    (□ ∀ p q r start stop step w,
      live_argument receiver p start -∗ live_argument receiver q stop -∗ live_argument receiver r step -∗
      runtime w None -∗ WP call_three api p (val_of_loc q) r
        {{ slice_new_post p q r start stop step w }})%I.

  Definition slice_get_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p i j x start stop w, ⌜val_to_Z i ssize_t = Some start⌝ -∗
      ⌜val_to_Z j ssize_t = Some stop⌝ -∗ ⌜allowed model kind w x⌝ -∗ receiver p x -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_args p i j)
        {{ sequence_result runtime receiver owned_ref p x (slice_get model kind x start stop w) }})%I.

  Definition splice_post (concrete : bool) p x start stop input w v : iProp Σ :=
    let action := if concrete then list_splice model else assign_slice model in
    (receiver p x ∗ ∃ out after, ⌜action x start stop input w out after⌝ ∗
      int_result runtime status_code out after v)%I.

  Definition slice_del_spec (api : loc) : iProp Σ :=
    (□ ∀ p i j x start stop w, ⌜val_to_Z i ssize_t = Some start⌝ -∗
      ⌜val_to_Z j ssize_t = Some stop⌝ -∗ receiver p x -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_args p i j) {{ splice_post false p x start stop None w }})%I.

  Definition slice_set_spec (concrete : bool) (api : loc) : iProp Σ :=
    (□ ∀ p i j q x start stop input w, ⌜val_to_Z i ssize_t = Some start⌝ -∗
      ⌜val_to_Z j ssize_t = Some stop⌝ -∗ ⌜concrete = true -> typed model ListPayload w x⌝ -∗
      receiver p x -∗ live_argument receiver q input -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_set_args p i j q)
        {{ v, live_argument receiver q input ∗ splice_post concrete p x start stop input w v }})%I.

  Definition slice_expr (api : loc) (a : loc * val * val) :=
    Call (Val api) (Val <$> slice_args a.1.1 a.1.2 a.2).
  Definition splice_expr (api : loc) (a : loc * val * val * loc) :=
    Call (Val api) (Val <$> slice_set_args a.1.1.1 a.1.1.2 a.1.2 a.2).

  Theorem slice_new_spec_equiv api :
    slice_new_spec api ⊣⊢ Iris.Slices.new_spec model runtime (live_argument receiver)
      (object_binding owned_ref (assign_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q r x y z w) "Hp Hq Hr Hw";
      iPoseProof ("Hapi" with "Hp Hq Hr Hw") as "H".
    - rewrite -object_resources_equiv.
      iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $)".
    - iEval (rewrite -object_resources_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[($ & $ & $) $]".
  Qed.

  Theorem slice_get_spec_equiv kind api :
    slice_get_spec kind api ⊣⊢ Iris.Slices.get_spec model runtime receiver index_value kind
      (object_binding owned_ref (slice_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i j x start stop w Hi Hj Hkind) "Hp Hw";
      iPoseProof ("Hapi" $! p i j x start stop w with "[//] [//] [//] Hp Hw") as "H".
    - by rewrite -object_resources_equiv.
    - by iEval (rewrite -object_resources_equiv) in "H".
  Qed.

  Theorem slice_del_spec_equiv api :
    slice_del_spec api ⊣⊢ Iris.Slices.delete_spec model runtime receiver index_value
      (int_binding status_code (slice_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i j x start stop w Hi Hj) "Hp Hw";
      iPoseProof ("Hapi" $! p i j x start stop w with "[//] [//] Hp Hw") as "H".
    - by rewrite -int_effect_equiv.
    - by iEval (rewrite -int_effect_equiv) in "H".
  Qed.

  Theorem slice_set_spec_equiv concrete api :
    slice_set_spec concrete api ⊣⊢ Iris.Slices.set_spec model runtime receiver
      (live_argument receiver) index_value concrete (int_binding status_code (splice_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i j q x start stop y w Hi Hj Hkind) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p i j q x start stop y w with "[//] [//] [//] Hp Hq Hw") as "H".
    - rewrite -int_effect_equiv.
      iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -int_effect_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma wp_whole_tuple api p i j x start stop w xs :
    index_value i start -> index_value j stop ->
    contents (arrays model) TuplePayload w x = Some xs -> exact_tuple model w x = true ->
    start <= 0 -> Z.of_nat (length xs) <= stop ->
    slice_get_spec (PayloadSlice TuplePayload) api -∗ receiver p x -∗ runtime w None -∗
    WP Call (Val api) (Val <$> slice_args p i j)
      {{ v, receiver p x ∗ optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hj Hxs Hexact Hlo Hhi) "Hapi Hp Hw".
    iEval (rewrite slice_get_spec_equiv) in "Hapi".
    iPoseProof (Iris.Slices.run_whole_tuple model runtime receiver index_value
      (object_binding owned_ref (slice_expr api)) p i j x start stop w xs Hi Hj Hxs Hexact Hlo Hhi
      with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & %Heq & $ & $)". subst out. by rewrite optional_ref_equiv.
  Qed.

  Lemma wp_splice api p i j q x start stop y w :
    index_value i start -> index_value j stop -> typed model ListPayload w x ->
    slice_set_spec true api -∗ receiver p x -∗ live_argument receiver q y -∗ runtime w None -∗
    WP Call (Val api) (Val <$> slice_set_args p i j q)
      {{ v, (live_argument receiver q y ∗ receiver p x) ∗
        status_post runtime (Iris.Slices.splice_result model x start stop y w) v }}.
  Proof.
    iIntros (Hi Hj Hlist) "Hapi Hp Hq Hw". iEval (rewrite slice_set_spec_equiv) in "Hapi".
    iPoseProof (Iris.Slices.run_splice model runtime receiver (live_argument receiver) index_value
      (int_binding status_code (splice_expr api)) p i j q x start stop y w Hi Hj Hlist
      with "Hapi Hp Hq Hw") as "H". by iEval (rewrite -int_effect_equiv) in "H".
  Qed.
End Slices.
