From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Audit.
From SnakeEyes.Iris Require Import Contract Audit.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Reference Binding Status AsciiConversion.

Section Audit.
  Context `{!refinedcG Σ}.
  Context {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition tuple_entry (api : loc) : binding Σ ((loc * Qp) * loc) (api_result unit E) :=
    int_binding status_code (λ a, call_pair api a.1.1 a.2).

  Definition tuple_api api :=
    tuple_spec m runtime name (live_argument receiver) (tuple_entry api).

  (* A zero-extra-argument call to PySys_Audit with a null format.
     The client never calls this entry at any other arity. *)
  Definition empty_api api :=
    empty_spec m runtime name
      (int_binding status_code (λ p, call_pair api p.1 NULL_loc)).

  Definition empty_client api :=
    empty_spec m runtime name (int_binding status_code (λ p, call_ptr api p.1)).

  Lemma tuple_as_empty api :
    tuple_api api -∗ empty_api api.
  Proof.
    iIntros "#Htuple !>" (p event w saved) "Hp Hw".
    by iApply (run_tuple_empty m runtime name (live_argument receiver) (tuple_entry api)
      p NULL_loc event w saved with "Htuple Hp [] Hw").
  Qed.

  Lemma wp_idle client p event w saved :
    enabled m w = false ->
    empty_client client -∗ name p event -∗ runtime w saved -∗
    WP call_ptr client p.1 {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ name p event ∗ runtime w saved }}.
  Proof.
    iIntros (Hoff) "Hapi Hp Hw".
    iPoseProof (run_idle m runtime name
      (int_binding status_code (λ p, call_ptr client p.1))
      p event w saved Hoff with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(-> & $ & $)". done.
  Qed.

  Variable pack : list O -> effect W O E.
  Variable null_item : W -> E -> W -> Prop.

  Definition single_entry (api : loc) :
      binding Σ ((loc * Qp) * (loc * Qp) * loc) (api_result unit E) :=
    int_binding status_code (λ a, call_three api a.1.1.1 (val_of_loc a.1.2.1) a.2).

  Definition single_api api :=
    single_spec m runtime name (live_argument receiver) pack null_item (single_entry api).

  Lemma wp_single_tuple api p q h event obj xs w saved :
    attached m w = true -> contents (tuple_ops m) TuplePayload w obj = Some xs ->
    single_api api -∗ name p event -∗ name q format_O -∗
    live_argument receiver h (Some obj) -∗ runtime w saved -∗
    WP call_three api p.1 (val_of_loc q.1) h {{ v, ∃ out,
      ⌜val_to_Z v i32 = Some (encode_result status_code (-1) out).1⌝ ∗
      name q format_O ∗ live_argument receiver h (Some obj) ∗
      event_post m runtime name p event (Some obj) w saved out }}.
  Proof.
    iIntros (Hready Htuple) "Hapi Hp Hq Hh Hw".
    iApply (run_single_tuple m runtime name (live_argument receiver) pack null_item
      (single_entry api) p q h event obj xs w saved Hready Htuple with "Hapi Hp Hq Hh Hw").
  Qed.
End Audit.
