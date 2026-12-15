From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Representation.
From SnakeEyes.Iris Require Import Contract ObjectCall Temporary.
Require SnakeEyes.Iris.Representation.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Binding ObjectCall Keyed
  Codecs WithTemporary.

Section Representation.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : render_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition render_spec op (api : loc) : iProp Σ :=
    (□ ∀ p arg w, live_argument receiver p arg -∗ runtime w None -∗ WP call_ptr api p
      {{ v, live_argument receiver p arg ∗ object_post runtime owned_ref (render model op arg w) v }})%I.

  Definition format_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x spec w, receiver p x -∗ live_argument receiver q spec -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ live_argument receiver q spec ∗
        object_post runtime owned_ref (format_call model x spec w) v }})%I.

  Definition buffer_from_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ WP call_ptr api p {{ v,
      receiver p x ∗ object_post runtime owned_ref (buffer_from model kind x w) v }})%I.

  Definition bytes_repr_spec (api : loc) : iProp Σ :=
    (□ ∀ p i x smart data w, ⌜val_to_Z i i32 = Some smart⌝ -∗
      ⌜buffer (codecs model) Bytes w x = Some data⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_index api p i {{ v, receiver p x ∗ object_post runtime owned_ref
        (build (strings (codecs model)) (bytes_literal smart data) w) v }})%I.

  Theorem render_spec_equiv op api :
    render_spec op api ⊣⊢
    Iris.Representation.render_spec model runtime (live_argument receiver) op
      (object_binding owned_ref (call_ptr api)).
  Proof.
    exact (object_call_equiv runtime (live_argument receiver) owned_ref (call_ptr api)
      (render model op)).
  Qed.

  Theorem format_spec_equiv api :
    format_spec api ⊣⊢
    Iris.Representation.format_spec model runtime receiver (live_argument receiver)
      (object_binding owned_ref (key_expr api)).
  Proof.
    rewrite /Iris.Representation.format_spec -object_keyed_equiv. iSplit.
    - iIntros "#H !>" (p q x spec w _) "Hp Hq Hw". by iApply ("H" with "Hp Hq Hw").
    - iIntros "#H !>" (p q x spec w) "Hp Hq Hw". by iApply ("H" with "[//] Hp Hq Hw").
  Qed.

  Theorem buffer_from_spec_equiv kind api :
    buffer_from_spec kind api ⊣⊢ Iris.Representation.buffer_from_spec model runtime receiver
      kind (object_binding owned_ref (call_ptr api)).
  Proof. exact (object_call_equiv runtime receiver owned_ref (call_ptr api) (buffer_from model kind)). Qed.

  Theorem bytes_repr_spec_equiv api :
    bytes_repr_spec api ⊣⊢
    Iris.Representation.bytes_repr_spec model runtime receiver (λ v n, val_to_Z v i32 = Some n)
      (object_binding owned_ref (λ a : loc * val, call_index api a.1 a.2)).
  Proof.
    iSplit; iIntros "#H !>" (p i x smart data w Hi Hbytes) "Hp Hw";
      iPoseProof ("H" $! p i x smart data w with "[//] [//] Hp Hw") as "Hcall".
    - by rewrite -object_resources_equiv.
    - by iEval (rewrite -object_resources_equiv) in "Hcall".
  Qed.

  Lemma wp_render_ascii api p arg w :
    render_spec Ascii api -∗ live_argument receiver p arg -∗ runtime w None -∗
    WP call_ptr api p {{ v,
      live_argument receiver p arg ∗ ∃ out after, new_ref_result runtime owned_ref out after v ∗
      ⌜match out with
       | Returned y => exists s, string_view (strings (codecs model)) after y s /\ Forall ascii_range s
       | Raised _ => True
       end⌝ }}.
  Proof.
    rewrite render_spec_equiv. iIntros "Hapi Hp Hw".
    iPoseProof (Iris.Representation.run_ascii model runtime (live_argument receiver)
      (object_binding owned_ref (call_ptr api)) p arg w with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after) "($ & Hw & Hrange)".
    iExists out, after. iFrame "Hrange". destruct out; by iFrame.
  Qed.

  Lemma wp_format_empty api p x w :
    exact_string (strings (codecs model)) w x = true ->
    format_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_pair api p NULL_loc {{ v, receiver p x ∗
      optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    intros Hx. rewrite format_spec_equiv. iIntros "Hapi Hp Hw".
    iPoseProof (Iris.Representation.run_exact_string_format model runtime receiver
      (live_argument receiver) (object_binding owned_ref (key_expr api)) p NULL_loc x w Hx
      with "Hapi Hp [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href (-> & $ & _ & $)]". by rewrite optional_ref_equiv.
  Qed.

  Lemma wp_bytes_from_integer api p x w :
    exact_integer model w x = true ->
    buffer_from_spec Bytes api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ receiver p x ∗
      ∃ e after, runtime after (Some e) }}.
  Proof.
    intros Hx. rewrite buffer_from_spec_equiv. iIntros "Hapi Hp Hw".
    iPoseProof (Iris.Representation.run_bytes_from_integer model runtime receiver
      (object_binding owned_ref (call_ptr api)) p x w Hx with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (e after ->) "[$ Hw]".
    iFrame "Href". by iExists e, after.
  Qed.

  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_ascii_bytes_calls client make encoder drop p arg w :
    fntbl_entry client (with_temporary make encoder drop) -∗
    render_spec Ascii make -∗ encoder_spec (codecs model) runtime receiver owned_ref ASCII encoder -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    live_argument receiver p arg -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p arg ∗
      object_post runtime owned_ref (ascii_bytes model release arg w) v }}.
  Proof.
    rewrite render_spec_equiv decref_spec_equiv.
    iIntros "Hfn Hmake Henc Hdrop Hloan Hp Hw".
    iPoseProof (Iris.Representation.run_ascii_bytes model runtime receiver (live_argument receiver)
      owned_ref pointer_value wp_if_precond release (projected_binding (call_ptr make) id)
      (projected_binding (call_ptr encoder) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p arg w with "Hmake Henc Hdrop Hloan Hp Hw") as "H".
    iPoseProof (wp_with_temporary client make encoder drop p
      (Iris.Representation.ascii_bytes_post model runtime (live_argument receiver) owned_ref
        pointer_value release p arg w) with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End Representation.
