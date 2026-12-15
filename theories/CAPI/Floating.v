From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Floating.
From SnakeEyes.Iris Require Import Contract Effects.
Require SnakeEyes.Iris.Floating.
From SnakeEyes.CAPI Require Import Unary Reference Binding ObjectCall.

Definition double_call (api : loc) (v : val) := Call (Val api) [Val v].
Definition complex_call (api : loc) (a : val * val) := Call (Val api) [Val a.1; Val a.2].
Definition query_call (api : loc) (_ : unit) := Call (Val api) [].

Section Floating.
  Context `{!refinedcG Σ}.
  Context {W O E D : Type}.
  Variable model : floating_model W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable decode : val -> option D.

  Definition represents v d := has_layout_val v (Layout 8 3) /\ decode v = Some d.

  Definition extract_post op p x w v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜extract model op x w out after⌝ ∗
      let '(d, err) := encode_result id (minus_one model) out in
      ⌜represents v d⌝ ∗ runtime after err)%I.

  Definition extract_spec op (api : loc) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ extract_post op p x w }})%I.

  Definition limit_spec which (api : loc) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ WP Call (Val api) []
      {{ v, ⌜represents v (bound model which)⌝ ∗ runtime w err }})%I.

  Definition from_double_spec (ctor : D -> construction D) (api : loc) : iProp Σ :=
    (□ ∀ v d w, ⌜represents v d⌝ -∗ runtime w None -∗ WP Call (Val api) [Val v]
      {{ object_post runtime owned_ref (build model (ctor d) w) }})%I.

  Definition complex_spec (api : loc) : iProp Σ :=
    (□ ∀ v u r i w, ⌜represents v r⌝ -∗ ⌜represents u i⌝ -∗ runtime w None -∗
      WP Call (Val api) [Val v; Val u]
        {{ object_post runtime owned_ref (build model (BoxComplex r i) w) }})%I.

  Definition parse_spec (api : loc) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ WP call_ptr api p
      {{ v, receiver p x ∗ object_post runtime owned_ref (parse_call model x w) v }})%I.

  Definition info_spec (api : loc) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ WP Call (Val api) []
      {{ object_post runtime owned_ref (info_call model w) }})%I.

  Definition extract_binding api : binding Σ loc (api_result D E) :=
    caesium_binding (call_ptr api)
      (λ v out, represents v (encode_result id (minus_one model) out).1).

  Definition limit_binding api : binding Σ unit val :=
    projected_binding (query_call api) id.

  (* The existing C interface exposes a raw result and a separately
     owned receiver. The logical binding carries a tagged result. *)
  Lemma extract_post_equiv op p x w v :
    extract_post op p x w v ⊣⊢
    ∃ out, ⌜represents v (encode_result id (minus_one model) out).1⌝ ∗
      unary_post runtime receiver (extract model op) p x w out.
  Proof.
    iSplit.
    - iIntros "[Hp H]". iDestruct "H" as (out after Hout) "H".
      iExists out. rewrite /unary_post. destruct out; iDestruct "H" as "[$ Hw]";
        iExists after; by iFrame.
    - iIntros "H". iDestruct "H" as (out Hv after Hout) "[$ Hw]".
      iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.

  Theorem extract_spec_equiv op api :
    extract_spec op api ⊣⊢
    Iris.Floating.extract_spec model runtime receiver op (extract_binding api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p x w) "Hp Hw";
      iApply (wp_wand with "(Hapi Hp Hw)"); iIntros (v) "H".
    - by iEval (rewrite extract_post_equiv) in "H".
    - by rewrite extract_post_equiv.
  Qed.

  Theorem limit_spec_equiv which api :
    limit_spec which api ⊣⊢
    Iris.Floating.limit_spec model runtime represents which (limit_binding api).
  Proof. done. Qed.

  Theorem from_double_spec_equiv ctor api :
    from_double_spec ctor api ⊣⊢
    Iris.Floating.from_double_spec model runtime represents ctor
      (object_binding owned_ref (double_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (v d w Hv) "Hw".
    - rewrite -(object_effect_equiv runtime owned_ref (double_call api)).
      by iApply ("Hapi" $! v d w with "[//] Hw").
    - iPoseProof ("Hapi" $! v d w with "[//] Hw") as "H".
      by iEval (rewrite -object_effect_equiv) in "H".
  Qed.

  Theorem complex_spec_equiv api :
    complex_spec api ⊣⊢ Iris.Floating.complex_spec model runtime represents
      (object_binding owned_ref (complex_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (v u r i w Hv Hu) "Hw".
    - rewrite -(object_effect_equiv runtime owned_ref (complex_call api)).
      by iApply ("Hapi" $! v u r i w with "[//] [//] Hw").
    - iPoseProof ("Hapi" $! v u r i w with "[//] [//] Hw") as "H".
      by iEval (rewrite -object_effect_equiv) in "H".
  Qed.

  Theorem parse_spec_equiv api :
    parse_spec api ⊣⊢ Iris.Floating.parse_spec model runtime receiver
      (object_binding owned_ref (call_ptr api)).
  Proof. apply object_call_equiv. Qed.

  Theorem info_spec_equiv api :
    info_spec api ⊣⊢ Iris.Floating.info_spec model runtime
      (object_binding owned_ref (query_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (w) "Hw".
    - rewrite -(object_effect_equiv runtime owned_ref (query_call api)).
      by iApply "Hapi".
    - iPoseProof ("Hapi" with "Hw") as "H".
      by iEval (rewrite -object_effect_equiv) in "H".
  Qed.

  Lemma wp_known_payload api h x d w :
    float_payload model w x = Some d ->
    extract_spec FloatValue api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr api h {{ v, ⌜represents v d⌝ ∗ receiver h x ∗ runtime w None }}.
  Proof.
    iIntros (Hx) "Hapi Hh Hw". iEval (rewrite extract_spec_equiv) in "Hapi".
    iPoseProof (Iris.Floating.run_payload model runtime receiver (extract_binding api)
      h x d w Hx with "Hapi Hh Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". by iDestruct "H" as (out Hv ->) "[$ $]".
  Qed.

  Lemma wp_limit_calls which ctor get make w :
    limit_spec which get -∗ from_double_spec ctor make -∗ runtime w None -∗
    WP Call (Val get) [] {{ v, WP double_call make v {{
      object_post runtime owned_ref (build model (ctor (bound model which)) w) }} }}.
  Proof.
    iIntros "Hget Hmake Hw".
    iEval (rewrite limit_spec_equiv) in "Hget".
    iEval (rewrite from_double_spec_equiv) in "Hmake".
    iPoseProof (Iris.Floating.run_limit model runtime represents which ctor
      (limit_binding get) (object_binding owned_ref (double_call make)) w
      with "Hget Hmake Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". by rewrite object_effect_equiv.
  Qed.

  Lemma wp_complex_limits_calls lo hi make w :
    limit_spec MinNormal lo -∗ limit_spec MaxFinite hi -∗ complex_spec make -∗
    runtime w None -∗
    WP Call (Val lo) [] {{ v, WP Call (Val hi) [] {{ u, WP complex_call make (v,u) {{
      object_post runtime owned_ref
        (build model (BoxComplex (bound model MinNormal) (bound model MaxFinite)) w) }} }} }}.
  Proof.
    iIntros "Hlo Hhi Hmake Hw".
    iEval (rewrite limit_spec_equiv) in "Hlo".
    iEval (rewrite limit_spec_equiv) in "Hhi".
    iEval (rewrite complex_spec_equiv) in "Hmake".
    iPoseProof (Iris.Floating.run_limits model runtime represents
      (limit_binding lo) (limit_binding hi) (object_binding owned_ref (complex_call make)) w
      with "Hlo Hhi Hmake Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (u) "H". by rewrite object_effect_equiv.
  Qed.
End Floating.
