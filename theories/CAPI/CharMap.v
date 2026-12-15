From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs CharMap.
From SnakeEyes.Iris Require Import Contract CharMap.
From SnakeEyes.CAPI Require Import Unary Binary Ternary CString Reference Binding ObjectCall.
Require SnakeEyes.Runtime.StatefulDecode.

Section Arguments.
  Context `{!refinedcG Σ}.

  Definition byte_input (p : loc * val) data : iProp Σ :=
    (⌜val_to_Z p.2 ssize_t = Some (character_count data)⌝ ∗ byte_buffer p.1 data)%I.

  (* Names are read-only. Preserve the exact fraction across conversion
     so that a shared constant and caller-owned storage can both be used. *)
  Definition encoding_name (p : loc * Qp) (name : option text) : iProp Σ :=
    optional_cstring_fraction p name.

  (* PyUnicode_GetDefaultEncoding returns the static UTF-8 name. *)
  Definition default_spec (api : loc) : iProp Σ :=
    (□ WP Call (Val api) [] {{ v, ∃ p q,
       ⌜val_to_loc v = Some p ∧ p.2 ≠ 0 ∧ (q < 1)%Qp⌝ ∗
       encoding_name (p,q) (Some default_name) }})%I.

  Definition default_entry (api : loc) : binding Σ unit (loc * Qp) :=
    caesium_binding (λ _ : unit, Call (Val api) [])
      (λ v n, val_to_loc v = Some n.1 ∧ n.1.2 ≠ 0 ∧ (n.2 < 1)%Qp).

  Theorem default_spec_equiv api :
    default_spec api ⊣⊢ default_name_spec encoding_name (default_entry api).
  Proof.
    iSplit; iIntros "#Hget !>"; iApply (wp_wand with "Hget"); iIntros (v) "Hname".
    - iDestruct "Hname" as (p q) "H". by iExists (p,q).
    - iDestruct "Hname" as ([p q]) "H". by iExists p,q.
  Qed.
End Arguments.

Section Maps.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : charmap_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition map_spec (api : loc) :=
    build_spec model runtime receiver (object_binding owned_ref (call_ptr api)).

  Definition charmap_encode_spec (api : loc) :=
    encode_spec model runtime receiver (live_argument receiver)
      (object_binding owned_ref (λ a : loc * loc, call_pair api a.1 a.2)).

  Definition charmap_decode_spec (api : loc) :=
    decode_spec model runtime (live_argument receiver) byte_input optional_cstring
      (object_binding owned_ref (λ a : loc * val * loc * loc,
        Call (Val api) [Val a.1.1.1; Val a.1.1.2; Val a.1.2; Val a.2])).

  Definition adapter_entry (api : loc) : binding Σ (loc * (loc * Qp) * loc) (api_result O E) :=
    object_binding owned_ref (λ a, call_three api a.1.1 (val_of_loc a.1.2.1) a.2).

  Definition conversion_spec op api :=
    adapter_spec model runtime receiver encoding_name optional_cstring op (adapter_entry api).

  Definition yields data (out : api_result O E) after :=
    match out with
    | Returned y => string_view (strings (codecs model)) after y data
    | Raised _ => True
    end.

  Lemma wp_default_bytes api p q frac x input data w :
    buffer (codecs model) Bytes w x = Some input ->
    StatefulDecode.parse StatefulDecode.U8 StatefulDecode.Native false input = Some (data, []) ->
    conversion_spec FromBuffer api -∗ receiver p x -∗
    encoding_name (q,frac) (Some default_name) -∗ runtime w None -∗
    WP call_three api p (val_of_loc q) NULL_loc {{ v, receiver p x ∗
      encoding_name (q,frac) (Some default_name) ∗ object_post runtime owned_ref (yields data) v }}.
  Proof.
    iIntros (Hx Hparse) "Hapi Hp Hname Hw".
    iPoseProof (run_default_bytes model runtime receiver encoding_name optional_cstring
      (adapter_entry api) p (q,frac) NULL_loc x input data w Hx Hparse
      with "Hapi Hp Hname [] Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & $ & _ & H)".
    iDestruct "H" as (after) "[Hw %Hout]".
    iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.

  Lemma wp_default_decode_calls from get p x input data w :
    buffer (codecs model) Bytes w x = Some input ->
    StatefulDecode.parse StatefulDecode.U8 StatefulDecode.Native false input = Some (data, []) ->
    conversion_spec FromBuffer from -∗ default_spec get -∗ receiver p x -∗ runtime w None -∗
    WP Call (Val get) [] {{ v, ∃ q frac, ⌜val_to_loc v = Some q ∧ q.2 ≠ 0 ∧ (frac < 1)%Qp⌝ ∗
      WP call_three from p (val_of_loc q) NULL_loc {{ r,
        receiver p x ∗ encoding_name (q,frac) (Some default_name) ∗
        object_post runtime owned_ref (yields data) r }} }}.
  Proof.
    intros Hx Hparse. rewrite default_spec_equiv. iIntros "Hfrom Hget Hp Hw".
    iPoseProof (run_default_decode model runtime receiver encoding_name optional_cstring
      (default_entry get) (adapter_entry from) p NULL_loc x input data w Hx Hparse
      with "Hget Hfrom Hp [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as ([q frac] Hv) "H".
    iExists q, frac. iSplit; first done.
    iApply (wp_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (out) "(Href & $ & $ & _ & H)".
    iDestruct "H" as (after) "[Hw %Hout]".
    iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.
End Maps.
