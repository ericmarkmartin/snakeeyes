From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Conversion.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Conversion.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Binding ObjectCall Keyed Scalar.

Section Conversion.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : conversion_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition conversion_post p o (action : api_result Object Exception -> World -> Prop) v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜action out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition conversion_spec op (api : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
      WP call_ptr api p {{ conversion_post p o (convert_call model op o w) }})%I.

  Definition base_spec (api : loc) : iProp Σ :=
    (□ ∀ p i radix o w, ⌜val_to_Z i i32 = Some radix⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_index api p i {{ conversion_post p o (base_call model o radix w) }})%I.

  Definition index_size_post p q o err w v : iProp Σ :=
    (receiver p o ∗ live_argument receiver q err ∗ ∃ out after,
      ⌜index_size model (max_int ssize_t) o err w out after⌝ ∗
      let '(n, pending) := encode_result id (-1) out in
      ⌜val_to_Z v ssize_t = Some n⌝ ∗ runtime after pending)%I.

  Definition valid_error w err :=
    match err with None => True | Some cls => exception_class model w cls end.

  Definition index_size_spec (api : loc) : iProp Σ :=
    (□ ∀ p q o err w, ⌜valid_error w err⌝ -∗
      receiver p o -∗ live_argument receiver q err -∗ runtime w None -∗
      WP call_pair api p q {{ index_size_post p q o err w }})%I.

  Definition base_expr api (a : loc * val) := call_index api a.1 a.2.
  Definition radix_value v n := val_to_Z v i32 = Some n.
  Definition size_entry api : binding Σ (loc * loc) (api_result Z Exception) :=
    scalar_binding ssize_t id (-1) (key_expr api).

  Theorem conversion_spec_equiv op api :
    conversion_spec op api ⊣⊢ Iris.Conversion.conversion_spec model runtime receiver op
      (object_binding owned_ref (call_ptr api)).
  Proof.
    exact (object_call_equiv runtime receiver owned_ref (call_ptr api) (convert_call model op)).
  Qed.

  Theorem base_spec_equiv api :
    base_spec api ⊣⊢ Iris.Conversion.base_spec model runtime receiver radix_value
      (object_binding owned_ref (base_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i n x w Hi) "Hp Hw";
      iPoseProof ("Hapi" $! p i n x w with "[//] Hp Hw") as "H".
    - by rewrite -object_resources_equiv.
    - by iEval (rewrite -object_resources_equiv) in "H".
  Qed.

  Theorem index_size_spec_equiv api :
    index_size_spec api ⊣⊢ Iris.Conversion.index_size_spec model (max_int ssize_t)
      runtime receiver (live_argument receiver) (size_entry api).
  Proof.
    unfold size_entry. iSplit; iIntros "#Hapi !>" (p q x err w Hvalid) "Hp Hq Hw";
      iPoseProof ("Hapi" with "[//] Hp Hq Hw") as "H".
    - rewrite -scalar_resources_equiv.
      iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -scalar_resources_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma wp_convert_exact op api p x w :
    conversion_path op (feature model w x) = AlreadyExact ->
    conversion_spec op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗ optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hexact) "Hapi Hp Hw". iEval (rewrite conversion_spec_equiv) in "Hapi".
    iPoseProof (Iris.Conversion.run_exact model runtime receiver op
      (object_binding owned_ref (call_ptr api)) p x w Hexact with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & %Heq & $ & $)". subst out. by rewrite optional_ref_equiv.
  Qed.

  Lemma wp_bad_radix api p i n x w :
    radix_value i n -> ¬ valid_base n ->
    base_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_index api p i {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, ⌜invalid_base model n w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hbad) "Hapi Hp Hw". iEval (rewrite base_spec_equiv) in "Hapi".
    iPoseProof (Iris.Conversion.run_invalid_base model runtime receiver radix_value
      (object_binding owned_ref (base_expr api)) p i n x w Hi Hbad with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & H)". iDestruct "H" as (e after [-> Herr]) "Hw".
    iSplitL "Href"; first done. iExists e, after. by iFrame.
  Qed.

  Lemma wp_index_clipped api p q x w n mid :
    (∀ out after, index_value model x w out after -> out = Returned n ∧ after = mid) ->
    index_size_spec api -∗ receiver p x -∗ live_argument receiver q None -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v ssize_t = Some (clip_index (max_int ssize_t) n)⌝ ∗
      receiver p x ∗ live_argument receiver q None ∗ runtime mid None }}.
  Proof.
    iIntros (Hknown) "Hapi Hp Hq Hw". iEval (rewrite index_size_spec_equiv) in "Hapi".
    iPoseProof (Iris.Conversion.run_clipped model (max_int ssize_t) runtime receiver
      (live_argument receiver) (size_entry api) p q x w (Returned n) mid Hknown
      with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hz) "(%Heq & $ & $ & $)". by subst out.
  Qed.

  Lemma wp_index_raised api p q x err w e mid :
    valid_error w err ->
    (∀ out after, index_value model x w out after -> out = Raised e ∧ after = mid) ->
    index_size_spec api -∗ receiver p x -∗ live_argument receiver q err -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      receiver p x ∗ live_argument receiver q err ∗ runtime mid (Some e) }}.
  Proof.
    iIntros (Hvalid Hknown) "Hapi Hp Hq Hw". iEval (rewrite index_size_spec_equiv) in "Hapi".
    iPoseProof (Iris.Conversion.run_index_error model (max_int ssize_t) runtime receiver
      (live_argument receiver) (size_entry api) p q x err w e mid Hvalid Hknown
      with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hz) "(%Heq & $ & $ & $)". by subst out.
  Qed.
End Conversion.
