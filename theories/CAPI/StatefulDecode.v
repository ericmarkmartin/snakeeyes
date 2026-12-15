From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text StatefulDecode.
From SnakeEyes.Iris Require Import Contract StatefulDecode.
From SnakeEyes.CAPI Require Import CString Reference ObjectCall.

Inductive signature := Stateful (enc : encoding) | Final16 | Final32.
Definition scheme sig := match sig with Stateful enc => enc | Final16 => U16 | Final32 => U32 end.
Definition order_code order := match order with Native => 0 | Little => -1 | Big => 1 end.

(* Absent arguments in the narrow and final forms have no stack slots. *)
Record buffers := Buffers {
  source_ptr : loc;
  count : val;
  errors_ptr : loc;
  order_ptr : loc;
  consumed_ptr : loc
}.

Definition call_decoder sig (api : loc) (a : buffers) : expr :=
  let args := [Val (source_ptr a); Val (count a); Val (errors_ptr a)] in
  Call (Val api) (args ++
    match sig with
    | Stateful U7 | Stateful U8 => [Val (consumed_ptr a)]
    | Stateful U16 | Stateful U32 => [Val (order_ptr a); Val (consumed_ptr a)]
    | Final16 | Final32 => [Val (order_ptr a)]
    end).

Section Slots.
  Context `{!refinedcG Σ}.

  Definition order_slot (p : loc) (bo : option byte_order) : iProp Σ :=
    match bo with
    | None => ⌜p = NULL_loc⌝
    | Some order => (∃ old, ⌜p.2 ≠ 0 ∧ has_layout_loc p (it_layout i32) ∧
                              val_to_Z old i32 = Some (order_code order)⌝ ∗ p ↦ old)%I
    end.

  Definition count_slot (p : loc) (saved : option val) : iProp Σ :=
    match saved with
    | None => ⌜p = NULL_loc⌝
    | Some old => (⌜p.2 ≠ 0 ∧ has_layout_loc p (it_layout ssize_t) ∧
                     has_layout_val old (it_layout ssize_t)⌝ ∗ p ↦ old)%I
    end.

  Definition count_post p saved (written : option Z) : iProp Σ :=
    match written with
    | None => count_slot p saved
    | Some n => (∃ data, ⌜val_to_Z data ssize_t = Some n⌝ ∗ count_slot p (Some data))%I
    end.

  Definition layout_ok sig a (saved : option val) req :=
    (source_ptr a).2 ≠ 0 ∧ val_to_Z (count a) ssize_t = Some (character_count (input req)) ∧
    counted req = match saved with None => false | Some _ => true end ∧
    match sig with
    | Stateful U7 | Stateful U8 => initial req = None
    | Stateful U16 | Stateful U32 => True
    | Final16 | Final32 => counted req = false
    end.

  Definition supplied sig a saved req : iProp Σ :=
    (⌜layout_ok sig a saved req⌝ ∗ byte_buffer (source_ptr a) (input req) ∗
      optional_cstring (errors_ptr a) (errors req) ∗ order_slot (order_ptr a) (initial req) ∗
      count_slot (consumed_ptr a) saved)%I.

  Definition restored a saved req order written : iProp Σ :=
    (byte_buffer (source_ptr a) (input req) ∗ optional_cstring (errors_ptr a) (errors req) ∗
      order_slot (order_ptr a) order ∗ count_post (consumed_ptr a) saved written)%I.
End Slots.

Section Decoding.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : decoder_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.

  Definition decoder_spec sig (api : loc) :=
    decode_spec model runtime (supplied sig) restored (scheme sig)
      (object_binding owned_ref (call_decoder sig api)).

  Lemma wp_invalid sig api a saved req w :
    strict model w (scheme sig) req -> parsed (scheme sig) req = None ->
    decoder_spec sig api -∗ supplied sig a saved req -∗ runtime w None -∗
    WP call_decoder sig api a {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      restored a saved req (order_after (scheme sig) req) None ∗
      ∃ e after, runtime after (Some e) }}.
  Proof.
    iIntros (Hstrict Hparse) "Hapi Ha Hw".
    iPoseProof (run_invalid model runtime (supplied sig) restored (scheme sig)
      (object_binding owned_ref (call_decoder sig api)) a saved req w Hstrict Hparse
      with "Hapi Ha Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & H)". iDestruct "H" as (e after ->) "Hw".
    iFrame "Href". iExists e, after. done.
  Qed.

  Definition valid_post sig a saved req data rest v : iProp Σ :=
    (∃ out written after, restored a saved req (order_after (scheme sig) req) written ∗
      new_ref_result runtime owned_ref out after v ∗
      ⌜match out with
       | Returned obj => string_view (strings model) after obj data ∧ written = consumed req rest
       | Raised _ => written = None ∨ written = consumed req rest
       end⌝)%I.

  Lemma wp_valid sig api a saved req w data rest :
    parsed (scheme sig) req = Some (data, rest) ->
    decoder_spec sig api -∗ supplied sig a saved req -∗ runtime w None -∗
    WP call_decoder sig api a {{ valid_post sig a saved req data rest }}.
  Proof.
    iIntros (Hparse) "Hapi Ha Hw".
    iPoseProof (run_valid model runtime (supplied sig) restored (scheme sig)
      (object_binding owned_ref (call_decoder sig api)) a saved req w data rest Hparse
      with "Hapi Ha Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]".
    iDestruct "H" as (written after) "(Ha & Hw & %Hresult)".
    iExists out, written, after. iFrame "Ha". destruct out; by iFrame.
  Qed.
End Decoding.
