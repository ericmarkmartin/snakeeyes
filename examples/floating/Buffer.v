From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs DecimalSurface
  Floating DoubleConversion FloatInput FloatToken FloatText BufferAccess BufferSnapshot
  BufferKeep FloatBuffer.
From SnakeEyes.CAPI Require Import Unary Reference Floating FloatText.
From SnakeEyes.Examples.Floating Require Import Code Input.
Local Open Scope Z_scope.

Section Exporter.
  Context `{!refinedcG Σ} {W O E D R B K T : Type}.
  Variable m : export_input W O E D R B K T.
  Variable select : W -> O -> surface.
  Variable prepare : O -> text -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation decoder := (from_exports m select prepare).
  Local Notation contract := (input_spec decoder runtime receiver owned).
  Local Notation q := (parser m).
  Local Notation fp := (floats (numbers q)).
  Local Notation get := (acquire (access m)).
  Local Notation close := (BufferAccess.release (access m)).
  Local Notation sample := (snapshot (codecs m) (image m)).
  Local Notation drop := (release m).

  Lemma wp_parse_export client api p x w :
    select w x = Exporter ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned (export_float m x w) v }}.
  Proof.
    iIntros (Hv) "Hfn Hapi Hx Hw".
    iPoseProof (wp_float_input decoder runtime receiver owned client api with "Hfn Hapi") as "H".
    iEval (rewrite input_equiv) in "H". rewrite -(selected m select prepare x w Hv).
    by iApply ("H" with "Hx Hw").
  Qed.

  Corollary wp_export_abstract client api :
    stable q -> close_stable m -> drop_stable m -> covered decoder ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    parse_spec fp runtime receiver owned client.
  Proof.
    intros Hfree Hc Hd Hcov.
    exact (wp_abstract_parse decoder runtime receiver owned client api Hfree Hd
      (export_values m select prepare Hfree Hc Hd) Hcov).
  Qed.

  (* Knowing the export and its bytes suffices to rule out success
     even when the original object's repr and release can both run. *)
  Theorem wp_hidden_suffix client api p x w i ready data :
    select w x = Exporter -> effect_at (get x 0) w (Returned i) ready ->
    image m ready i = Some data -> In 0 data ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ∃ e after,
      ⌜export_float m x w (Raised e) after⌝ ∗ new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    iIntros (Hv Hg Hdata Hz) "Hfn Hapi Hx Hw".
    iPoseProof (wp_parse_export client api p x w Hv with "Hfn Hapi Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hout". destruct out as [y|e].
    - destruct (export_complete m _ _ _ _ Hstep) as
        (i' & ready' & other & Hget & [Himage _] & Hnone & _).
      apply Hg in Hget as [[= ->] ->]. congruence.
    - iExists e,after. by iFrame.
  Qed.

  Theorem wp_kept_copy client api p x w i ready tmp data copied out mid closed after :
    select w x = Exporter ->
    effect_at (get x 0) w (Returned i) ready ->
    effect_at (sample i) ready (Returned (tmp,data)) copied ->
    effect_at (float_bytes q x data) copied out mid ->
    (forall last, close i (pending out) mid last <-> last = closed) ->
    (forall last, drop tmp (pending out) closed last <-> last = after) ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hv Hg Hsample Hread Hclose Hd) "Hfn Hapi Hx Hw".
    iPoseProof (wp_parse_export client api p x w Hv with "Hfn Hapi Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hstep) "Hout".
    have Hexact := kept_at (access m) (codecs m) (image m) (refuse m) drop (float_bytes q)
      x w i ready tmp data copied out mid closed after Hg Hsample Hread Hclose Hd.
    by apply Hexact in Hstep as [-> ->].
  Qed.

  Theorem wp_copy_oom client api p x w i ready e failed after :
    select w x = Exporter ->
    effect_at (get x 0) w (Returned i) ready -> effect_at (sample i) ready (Raised e) failed ->
    (forall last, close i (Some e) failed last <-> last = after) ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    iIntros (Hv Hg Hsample Hclose) "Hfn Hapi Hx Hw".
    iPoseProof (wp_parse_export client api p x w Hv with "Hfn Hapi Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hstep) "Hout".
    have Hexact := failed_copy_at (access m) (codecs m) (image m) (refuse m) drop
      (float_bytes q) x w i ready e failed after Hg Hsample Hclose.
    by apply Hexact in Hstep as [-> ->].
  Qed.
End Exporter.
