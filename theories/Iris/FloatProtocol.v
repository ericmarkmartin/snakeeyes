From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Floating IndexedInteger
  FloatMethods NumberFloat.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan RootedOperation
  Publication LengthConversion Realization PublishedExecution ScalarLoan FloatMethods
  NumberFloat ObjectCall.
Require SnakeEyes.Iris.Floating.

(* Both public entry points share method selection, validation, index
   acquisition and temporary cleanup. An implementation can supply
   them once and choose a separate representation for the scalar. *)
Record float_services (Σ : gFunctors) (O E D : Type) := Services {
  invoke : binding Σ O (api_result O E);
  wrong : binding Σ (O * O) (api_result D E);
  warn : binding Σ (O * O) (api_result unit E);
  drop : binding Σ O unit;
  box : binding Σ D (api_result O E);
  get_index : binding Σ O (api_result (O * Z) E);
  read_long : binding Σ O (api_result D E);
  retain : binding Σ O (api_result O E);
  fail : binding Σ O (api_result D E);
  parser : binding Σ O (api_result O E)
}.
Arguments Services {Σ O E D} _ _ _ _ _ _ _ _ _ _.
Arguments invoke {Σ O E D} _.
Arguments wrong {Σ O E D} _.
Arguments warn {Σ O E D} _.
Arguments drop {Σ O E D} _.
Arguments box {Σ O E D} _.
Arguments get_index {Σ O E D} _.
Arguments read_long {Σ O E D} _.
Arguments retain {Σ O E D} _.
Arguments fail {Σ O E D} _.
Arguments parser {Σ O E D} _.

Section Protocol.
  Context {Σ : gFunctors} {W O E D : Type}.
  Variable p : float_methods W O E D.
  Variable parse : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable s : float_services Σ O E D.
  Local Notation handles := (logical_handle hold).
  Local Notation operation := (rooted_operation runtime hold).
  Local Notation m := (indices p).

  Definition service_spec : iProp Σ :=
    (□ (operation (invoke_float p) (invoke s) ∗
      invalid_spec p runtime hold (wrong s) ∗ warning_spec p runtime hold (warn s) ∗
      drop_value_spec runtime hold (release m) (drop s) ∗ box_spec p runtime hold (box s) ∗
      acquire_index_spec runtime hold (index m) (get_index s) ∗
      Iris.Floating.extract_spec (arithmetic p) runtime handles LongValue (read_long s) ∗
      operation succeed (retain s) ∗
      loan_operation runtime hold scalar (λ x, reject (invalid_real p x)) (fail s) ∗
      operation parse (parser s)))%I.

  Definition via_index := indexed_entry (get_index s) (read_long s) (drop s).
  Definition as_float := float_entry p runtime (invoke s) (wrong s) (warn s) (drop s) (box s).
  Definition as_double := FloatMethods.double_entry p runtime (invoke s) (wrong s) (warn s) (drop s).
  Definition float_core := number_entry p runtime (retain s) as_float (parser s) via_index (box s).
  Definition float_api := publish_binding float_core publish_logical.
  Definition double_api := NumberFloat.double_entry p runtime as_double via_index (fail s).

  Lemma implement_cores :
    exact_payload p -> after_warning p -> service_spec -∗
    operation (number_float p parse) float_core ∗
    loan_operation runtime hold scalar (number_double p) double_api.
  Proof.
    iIntros (Hex Hstable) "#(Hi & He & Hw & Hd & Hb & Hg & Hc & Hr & Hf & Hp)".
    iPoseProof (implement_indexed p runtime hold _ _ _ with "Hg Hc Hd") as "#Hindex".
    iSplit.
    - iApply (implement_float p parse runtime hold _ _ _ _ _ with "Hr [] Hindex Hb Hp").
      by iApply (implement_slot_float p runtime hold _ _ _ _ _ Hstable with "Hi Hw He Hd Hb").
    - iApply (implement_double p runtime hold _ _ _ with "[] Hindex Hf").
      by iApply (implement_slot_double p runtime hold _ _ _ _ Hex Hstable with "Hi Hw He Hd").
  Qed.

  Theorem implement_pair :
    exact_payload p -> after_warning p -> service_spec -∗
    float_spec p parse runtime handles (owned_binding (@eq (option O)) handles float_api) ∗
    double_spec p runtime handles double_api.
  Proof.
    iIntros (Hex Hstable) "H".
    iDestruct (implement_cores Hex Hstable with "H") as "[Hfloat Hdouble]".
    rewrite /double_spec scalar_equiv. iFrame "Hdouble".
    iApply (publish_rooted runtime hold _ _ publish_logical _ float_core with "[] Hfloat").
    iApply logical_publication.
  Qed.

  Definition complete :=
    realizable (invoke s) /\ realizable (wrong s) /\ realizable (warn s) /\
    realizable (drop s) /\ realizable (box s) /\ realizable (get_index s) /\
    realizable (read_long s) /\ realizable (retain s) /\ realizable (fail s) /\
    realizable (parser s).

  Lemma realize_cores : complete -> realizable float_core /\ realizable double_api.
  Proof.
    intros (Hi & He & Hw & Hd & Hb & Hg & Hc & Hr & Hf & Hp).
    have Hindex : realizable via_index := realize_indexed _ _ _ Hg Hc Hd.
    split.
    - apply realize_float; [done| |done|done|done].
      by apply realize_slot_float.
    - apply realize_double; [by apply realize_slot_double|done|done].
  Qed.
  Lemma realize_pair : complete -> realizable float_api /\ realizable double_api.
  Proof.
    intros H. destruct (realize_cores H) as [Hf Hd].
    split; last done. by apply realize_logical.
  Qed.
End Protocol.
