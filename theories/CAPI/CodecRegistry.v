From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text CodecRegistry.
From SnakeEyes.Iris Require Import Contract CodecRegistry.
From SnakeEyes.CAPI Require Import Unary Binary Ternary CString Reference Status Binding ObjectCall.

Definition status_number {E} (out : api_result unit E) :=
  (encode_result status_code (-1) out).1.

Section Registry.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : registry_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition status_entry {Arg} (call : Arg -> expr) : binding Σ Arg (api_result unit E) :=
    int_binding status_code call.

  Definition change_spec op (api : loc) :=
    path_spec model runtime receiver op (status_entry (call_ptr api)).

  Definition known_entry (api : loc) : binding Σ loc (api_result bool E) :=
    int_binding bool_code (call_ptr api).

  Definition known_spec (api : loc) :=
    probe_spec model runtime cstring (known_entry api).

  Definition item_spec dir (api : loc) :=
    component_spec model runtime cstring dir (object_binding owned_ref (call_ptr api)).

  Definition lookup_spec (api : loc) :=
    handler_spec model runtime optional_cstring (object_binding owned_ref (call_ptr api)).

  Definition register_spec (api : loc) :=
    install_spec model runtime receiver cstring
      (status_entry (λ p : loc * loc, call_pair api p.1 p.2)).

  Definition make_incremental_spec dir (api : loc) :=
    incremental_spec model runtime cstring optional_cstring dir
      (object_binding owned_ref (λ p : loc * loc, call_pair api p.1 p.2)).

  Definition three_entry (api : loc) : binding Σ (loc * loc * loc) (api_result O E) :=
    object_binding owned_ref (λ p, call_three api p.1.1 (val_of_loc p.1.2) p.2).

  Definition make_stream_spec dir (api : loc) :=
    stream_spec model runtime receiver cstring optional_cstring dir (three_entry api).

  Definition conversion_spec dir (api : loc) :=
    convert_spec model runtime receiver cstring optional_cstring dir (three_entry api).

  Lemma wp_known api p name w :
    known_spec api -∗ cstring p name -∗ runtime w None -∗
    WP call_ptr api p {{ v, cstring p name ∗ ∃ b after,
      ⌜val_to_Z v i32 = Some (bool_code b)⌝ ∗ ⌜known model name w (Returned b) after⌝ ∗
      runtime after None }}.
  Proof.
    iIntros "Hapi Hp Hw". iPoseProof (run_probe with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(%Hv & $ & H)". iDestruct "H" as (b after -> Hb) "Hw".
    iExists b, after. by iFrame.
  Qed.

  Lemma wp_absent api p f w :
    ~ In f (search_path model w) ->
    change_spec Unregister api -∗ receiver p f -∗ runtime w None -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ receiver p f ∗ runtime w None }}.
  Proof.
    iIntros (Habsent) "Hapi Hp Hw".
    iPoseProof (run_absent _ _ _ _ _ _ _ Habsent with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(%Hv & -> & $ & $)". done.
  Qed.

  Definition fresh_result f (mid : W) (out : api_result O E) after :=
    match out with Returned obj => obj = f /\ after = mid | Raised _ => True end.

  Lemma wp_fresh api p name f w mid :
    handlers model w name = None -> register_error model name f w (Returned tt) mid ->
    lookup_spec api -∗ cstring p name -∗ runtime mid None -∗
    WP call_ptr api p {{ v, cstring p name ∗
      object_post runtime owned_ref (fresh_result f mid) v }}.
  Proof.
    iIntros (Hfresh Hset) "Hapi Hp Hw".
    iPoseProof (run_fresh model runtime optional_cstring (object_binding owned_ref (call_ptr api))
      p name f w mid Hfresh Hset with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & H)". iDestruct "H" as (after Hout) "Hw".
    rewrite object_post_equiv. iExists out, after. iSplit; first done.
    rewrite -Iris.ObjectCall.result_reference_equiv. iFrame.
  Qed.
End Registry.
