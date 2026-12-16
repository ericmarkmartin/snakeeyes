From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integral.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Integral.
From SnakeEyes.CAPI Require Import Unary Binary Reference Binding ObjectCall Scalar.

Inductive extraction :=
| AsInt | AsLong | AsLongLong | AsSize | AsUnsignedLong | AsUnsignedLongLong
| AsUnsignedLongMask | AsUnsignedLongLongMask.

Definition target_type op :=
  match op with
  | AsInt => i32
  | AsLong | AsLongLong => i64
  | AsSize => size_t
  | _ => u64
  end.
Definition policy op :=
  match op with
  | AsInt | AsLong | AsLongLong => CheckedSigned
  | AsUnsignedLongMask | AsUnsignedLongLongMask => MaskUnsigned
  | _ => CheckedUnsigned
  end.

Inductive creation :=
| FromLong | FromLongLong | FromSsize | FromUnsignedLong | FromUnsignedLongLong
| FromSize | BoolFromLong.
Definition source_type op :=
  match op with
  | FromLong | FromLongLong | BoolFromLong => i64
  | FromSsize => ssize_t
  | FromSize => size_t
  | _ => u64
  end.
Definition kind op := match op with BoolFromLong => MakeBool | _ => MakeInt end.

Section Integral.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : integral_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  (* This contract is parametric in the conversion effect. For an
     indexed CPython model, use IntegerProfile.extraction_spec to select
     the cleanup order. AsLongLong can release the temporary while an
     overflow error is already pending. *)
  Definition narrow_post op p obj w v : iProp Σ :=
    let it := target_type op in
    let sentinel := match policy op with CheckedSigned => -1 | _ => max_int it end in
    (receiver p obj ∗ ∃ out after, ⌜narrow model (policy op) (max_int it) obj w out after⌝ ∗
      let '(n, err) := encode_result id sentinel out in
      ⌜val_to_Z v it = Some n⌝ ∗ runtime after err)%I.

  Definition narrow_spec op (api : loc) : iProp Σ :=
    (□ ∀ p obj w, receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ narrow_post op p obj w }})%I.

  Definition overflow_post p slot obj w v : iProp Σ :=
    (receiver p obj ∗ ∃ out after flag, ⌜extract model CheckedSigned obj w out after⌝ ∗
      let '((n, sign), err) := encode_result (report_overflow (max_int i64)) (-1, 0) out in
      ⌜val_to_Z v i64 = Some n /\ val_to_Z flag i32 = Some sign⌝ ∗
      slot ↦ flag ∗ runtime after err)%I.

  Definition overflow_spec (api : loc) : iProp Σ :=
    (□ ∀ p slot obj w, receiver p obj -∗ slot ↦|it_layout i32| -∗ runtime w None -∗
      WP call_pair api p slot {{ overflow_post p slot obj w }})%I.

  Definition construct_post op n w v : iProp Σ :=
    (∃ out after, ⌜construct model (kind op) n w out after⌝ ∗
      new_ref_result runtime owned_ref out after v)%I.

  Definition construct_spec op (api : loc) : iProp Σ :=
    (□ ∀ value n w, ⌜val_to_Z value (source_type op) = Some n⌝ -∗ runtime w None -∗
      WP Call (Val api) [Val value] {{ construct_post op n w }})%I.

  Definition sentinel op :=
    match policy op with CheckedSigned => -1 | _ => max_int (target_type op) end.
  Definition narrow_entry op api : binding Σ loc (api_result Z Exception) :=
    scalar_binding (target_type op) id (sentinel op) (call_ptr api).
  Definition overflow_pair (out : api_result Z Exception) :=
    (encode_result (report_overflow (max_int i64)) (-1, 0) out).1.
  Definition overflow_entry api : binding Σ loc (api_result Z Exception) :=
    scalar_output i64 i32 overflow_pair (call_pair api).
  Definition source_value op v n := val_to_Z v (source_type op) = Some n.
  Definition construct_call (api : loc) (v : val) := Call (Val api) [Val v].

  Theorem narrow_spec_equiv op api :
    narrow_spec op api ⊣⊢ Iris.Integral.narrow_spec model runtime receiver (policy op)
      (max_int (target_type op)) (narrow_entry op api).
  Proof.
    exact (scalar_unary_equiv runtime (target_type op) id (sentinel op) receiver
      (narrow model (policy op) (max_int (target_type op))) api).
  Qed.

  Theorem overflow_spec_equiv api :
    overflow_spec api ⊣⊢ Iris.Integral.overflow_spec model runtime receiver (overflow_entry api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p x w) "Hp Hw". iIntros (slot) "Hslot".
      iApply (wp_wand with "(Hapi Hp Hslot Hw)"). iIntros (v) "[Hp H]".
      iDestruct "H" as (out after flag Hout) "H". iExists out, flag. rewrite /overflow_pair.
      destruct out as [n|e]; simpl.
      + destruct (report_overflow (max_int i64) n) as [num sign].
        iDestruct "H" as "($ & $ & Hw)". iExists after. by iFrame.
      + iDestruct "H" as "($ & $ & Hw)". iExists after. by iFrame.
    - iIntros "#Hapi !>" (p slot x w) "Hp Hslot Hw".
      iPoseProof ("Hapi" with "Hp Hw") as "H".
      iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
      iDestruct "H" as (out flag Hz) "[Hslot H]". iDestruct "H" as (after Hout) "[$ Hw]".
      iExists out, after, flag. iSplit; first done. destruct out as [n|e]; last by iFrame.
      rewrite /overflow_pair /= in Hz. simpl.
      destruct (report_overflow (max_int i64) n) as [num sign]. by iFrame.
  Qed.

  Theorem construct_spec_equiv op api :
    construct_spec op api ⊣⊢ Iris.Integral.construct_spec model runtime (source_value op)
      (kind op) (object_binding owned_ref (construct_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (v n w Hv) "Hw";
      iPoseProof ("Hapi" $! v n w with "[//] Hw") as "H".
    - by rewrite -object_effect_equiv.
    - by iEval (rewrite -object_effect_equiv) in "H".
  Qed.

  Lemma wp_checked_known op api p x w n :
    policy op ≠ MaskUnsigned -> integer_payload model w x = Some n ->
    bounds (policy op) (max_int (target_type op)) n ->
    narrow_spec op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v (target_type op) = Some n⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hpolicy Hpayload Hrange) "Hapi Hp Hw". iEval (rewrite narrow_spec_equiv) in "Hapi".
    iPoseProof (Iris.Integral.run_checked model runtime receiver (policy op)
      (max_int (target_type op)) (narrow_entry op api) p x w n Hpolicy Hpayload Hrange
      with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hz) "(%Heq & $ & $)".
    by subst out.
  Qed.

  Lemma wp_mask_known op api p x w n :
    policy op = MaskUnsigned -> integer_payload model w x = Some n ->
    narrow_spec op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v (target_type op) =
      Some (n mod (max_int (target_type op) + 1))⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hpolicy Hpayload) "Hapi Hp Hw". iEval (rewrite narrow_spec_equiv Hpolicy) in "Hapi".
    iPoseProof (Iris.Integral.run_mask model runtime receiver
      (max_int (target_type op)) (narrow_entry op api) p x w n Hpayload
      with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hz) "(%Heq & $ & $)".
    by subst out.
  Qed.

  Lemma wp_overflow_known api p slot x w n :
    integer_payload model w x = Some n ->
    overflow_spec api -∗ receiver p x -∗ slot ↦|it_layout i32| -∗ runtime w None -∗
    WP call_pair api p slot {{ v, receiver p x ∗ ∃ flag,
      ⌜val_to_Z v i64 = Some (report_overflow (max_int i64) n).1 ∧
       val_to_Z flag i32 = Some (report_overflow (max_int i64) n).2⌝ ∗
      slot ↦ flag ∗ runtime w None }}.
  Proof.
    iIntros (Hpayload) "Hapi Hp Hslot Hw". iEval (rewrite overflow_spec_equiv) in "Hapi".
    iPoseProof (Iris.Integral.run_overflow_known model runtime receiver (overflow_entry api)
      p x w n Hpayload with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
    iDestruct "H" as (out flag Hz) "(Hslot & %Heq & $ & Hw)". subst out.
    iExists flag. by iFrame.
  Qed.

  Lemma wp_bool_known api v n w :
    source_value BoolFromLong v n -> construct_spec BoolFromLong api -∗ runtime w None -∗
    WP Call (Val api) [Val v] {{ r,
      optional_ref owned_ref (Some (boolean model (negb (n =? 0)))) r ∗ runtime w None }}.
  Proof.
    iIntros (Hv) "Hapi Hw". iEval (rewrite construct_spec_equiv) in "Hapi".
    iPoseProof (Iris.Integral.run_bool model runtime (source_value BoolFromLong)
      (object_binding owned_ref (construct_call api)) v n w Hv with "Hapi Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "H". iDestruct "H" as (out) "(Href & %Heq & $)".
    subst out. by rewrite optional_ref_equiv.
  Qed.
End Integral.
