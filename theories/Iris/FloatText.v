From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text DecimalChars DecimalSurface
  Floating DoubleConversion FloatInput FloatText.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods RootedOperation
  Loan ObjectCall Publication LengthConversion DecimalSurface RetainDuring FloatInput Realization
  RealizeEffects UnaryRefinement.
Require SnakeEyes.Iris.Floating.

Section Input.
  Context {Σ : gFunctors} {W O E D R : Type}.
  Variable m : float_input W O E D R.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation q := (scalar m).
  Local Notation result := (api_result O E).
  Local Notation call := (binding Σ O result).
  Local Notation operation := (rooted_operation runtime hold).
  Variable retain : call.
  Variable allocate : binding Σ (O * text) result.
  Variable checked : binding Σ (O * text) result.
  Variable drop : binding Σ O unit.
  Variable buffer : call.

  Definition parsed data := reindex_binding checked (λ x, (x,data)).
  Definition surface_entry k :=
    match k with
    | Characters ascii data => during_entry (prepared_entry retain allocate ascii data)
        (parsed (digits ascii data)) drop
    | Binary data => parsed data
    | Exporter => buffer
    end.
  Definition input_entry := dispatch_entry runtime (surface_of m) surface_entry.

  Lemma run_parsed data :
    bytes_spec q runtime hold checked -∗
    operation (λ x, float_bytes q x data) (parsed data).
  Proof.
    iIntros "#Hread !>" (x w) "Hx Hw".
    by iApply ("Hread" $! (x,data) with "Hx Hw").
  Qed.

  Theorem implement_input :
    operation succeed retain -∗ ascii_spec runtime hold (prepare_text m) allocate -∗
    bytes_spec q runtime hold checked -∗ drop_value_spec runtime hold (drop_text m) drop -∗
    operation (from_buffer m) buffer -∗ operation (read_float m) input_entry.
  Proof.
    iIntros "#Hretain #Hallocate #Hread #Hdrop #Hbuffer".
    iApply (implement_dispatch runtime hold (surface_of m) surface_entry (parse_surface m)).
    iIntros ([ascii data|data|]).
    - iApply (implement_during runtime hold hold hold (prepared_entry retain allocate ascii data)
        (parsed (digits ascii data)) drop (λ x, prepare_ascii (prepare_text m) x ascii data)
        (λ x, float_bytes q x (digits ascii data)) (drop_text m) with "[] [] Hdrop").
      + by iApply (implement_ascii with "Hretain Hallocate").
      + by iApply (run_parsed with "Hread").
    - by iApply (run_parsed with "Hread").
    - done.
  Qed.

  Lemma realize_input :
    realizable retain -> realizable allocate -> realizable checked ->
    realizable drop -> realizable buffer -> realizable input_entry.
  Proof.
    intros Hr Ha Hc Hd Hb. apply realize_dispatch. intros [ascii data|data|].
    - apply realize_during; last done.
      + by apply realize_prepared.
      + by apply realize_reindex.
    - by apply realize_reindex.
    - done.
  Qed.

  Context {H : Type}.
  Variable receiver : H -> O -> iProp Σ.
  Definition input_spec := unary_spec runtime receiver (read_float m).

  Lemma public_input {V Handle} resolve denotes (owns : Handle -> O -> iProp Σ)
      (publish : binding Σ result V) :
    loan_spec runtime receiver hold resolve -∗
    publication_spec runtime hold denotes owns publish -∗
    operation succeed retain -∗ ascii_spec runtime hold (prepare_text m) allocate -∗
    bytes_spec q runtime hold checked -∗ drop_value_spec runtime hold (drop_text m) drop -∗
    operation (from_buffer m) buffer -∗ input_spec
      (owned_binding denotes owns (loan_binding resolve (publish_binding input_entry publish))).
  Proof.
    iIntros "Hr Hp Hretain Hallocate Hread Hdrop Hbuffer".
    iApply (publish_loan runtime receiver hold hold resolve denotes owns publish
      (read_float m) input_entry with "Hr Hp").
    by iApply (implement_input with "Hretain Hallocate Hread Hdrop Hbuffer").
  Qed.

  Lemma project_input entry :
    stable q -> text_stable m -> buffer_values m -> covered m ->
    input_spec entry -∗ Iris.Floating.parse_spec (floats (numbers q)) runtime receiver entry.
  Proof.
    intros Hfree Hd Hb Hcover. apply unary_refines.
    exact (projects_parse m Hfree Hd Hb Hcover).
  Qed.
End Input.
