From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Floating Conversion FloatMethods
  NumberFloat IndexedInteger.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan RootedOperation
  RootedTest Publication LengthConversion Realization RealizeEffects Consumption
  ScalarLoan FloatMethods UnaryRefinement ObjectCall.
Require SnakeEyes.Iris.Floating SnakeEyes.Iris.Conversion.

Section Dispatch.
  Context {Σ : gFunctors} {W O E D : Type}.
  Variable p : float_methods W O E D.
  Variable parse : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation raw := (api_result D E).
  Local Notation result := (api_result O E).
  Local Notation fp := (arithmetic p).
  Local Notation operation := (rooted_operation runtime hold).
  Local Notation unboxed := (loan_operation runtime hold scalar).
  Local Notation has := (inspect runtime (has_float p)).
  Local Notation extract_entry := (payload_entry p runtime).

  Variable retain slot parser : binding Σ O result.
  Variable slot_value indexed fail : binding Σ O raw.
  Variable box : binding Σ D result.
  Definition observe kind := inspect runtime (λ w x, flags p w x kind).

  Definition fallback_entry :=
    branch has (chain_binding extract_entry box) parser.
  Definition number_entry :=
    branch (observe ExactFloat) retain
      (branch (observe HasFloat) slot
        (branch (observe HasIndex) (chain_binding indexed box) fallback_entry)).
  Definition convert_entry :=
    branch (observe HasFloat) slot_value (branch (observe HasIndex) indexed fail).
  Definition double_entry := branch has extract_entry convert_entry.

  Lemma implement_fallback :
    box_spec p runtime hold box -∗ operation parse parser -∗
    operation (fallback p parse) fallback_entry.
  Proof.
    iIntros "#Hbox #Hparse !>" (x w) "Hx Hw".
    iPoseProof (inspect_ok runtime hold (has_float p)) as "#Htest".
    iApply (run_branch runtime hold (has_float p) has (chain_binding extract_entry box)
      parser x w _ with "Htest Hx Hw").
    iIntros "Hx Hw". unfold fallback. destruct (has_float p w x) eqn:Hp;
      last by iApply ("Hparse" with "Hx Hw").
    iPoseProof (run_payload p runtime hold x x w Hp with "Hx Hw") as "H".
    iApply (run_chain runtime extract_entry box x (read p x) (boxed p) w _ _ with "H").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (d mid _) "[Hx Hd] Hw". by iApply (run_effect_frame with "Hx (Hbox Hd Hw)").
  Qed.

  Theorem implement_float :
    operation succeed retain -∗ operation (slot_float p) slot -∗
    unboxed (index_double p) indexed -∗ box_spec p runtime hold box -∗
    operation parse parser -∗ operation (number_float p parse) number_entry.
  Proof.
    iIntros "#Hretain #Hslot #Hindex #Hbox #Hparse".
    iPoseProof (implement_fallback with "Hbox Hparse") as "#Htail".
    iPoseProof (chain_consumer runtime hold scalar hold indexed box
      (index_double p) (boxed p) with "Hindex Hbox") as "#Hboxed".
    iPoseProof (inspect_ok runtime hold (λ w x, flags p w x HasIndex)) as "#Hhas".
    iPoseProof (choose_operation runtime hold hold _ _ _ _ _ _ with "Hhas Hboxed Htail")
      as "#Hother".
    iPoseProof (inspect_ok runtime hold (λ w x, flags p w x HasFloat)) as "#Hmethod".
    iPoseProof (choose_operation runtime hold hold _ _ _ _ _ _ with "Hmethod Hslot Hother")
      as "#Hmethods".
    iPoseProof (inspect_ok runtime hold (exact p)) as "#Hexact".
    iApply (choose_operation runtime hold hold (exact p) succeed _
      with "Hexact Hretain Hmethods").
  Qed.

  Theorem implement_double :
    unboxed (slot_double p) slot_value -∗ unboxed (index_double p) indexed -∗
    unboxed (λ x, reject (invalid_real p x)) fail -∗
    unboxed (number_double p) double_entry.
  Proof.
    iIntros "#Hslot #Hindex #Hfail".
    iPoseProof (inspect_ok runtime hold (λ w x, flags p w x HasIndex)) as "#Hhas".
    iPoseProof (choose_operation runtime hold scalar _ _ _ _ _ _ with "Hhas Hindex Hfail")
      as "#Hother".
    iPoseProof (inspect_ok runtime hold (λ w x, flags p w x HasFloat)) as "#Hmethod".
    iPoseProof (choose_operation runtime hold scalar _ _ _ _ _ _ with "Hmethod Hslot Hother")
      as "#Hmethods".
    iIntros "!>" (x w) "Hx Hw".
    iPoseProof (inspect_ok runtime hold (has_float p)) as "#Htest".
    iApply (run_branch runtime hold (has_float p) has extract_entry
      convert_entry x w _ with "Htest Hx Hw").
    iIntros "Hx Hw". unfold number_double. destruct (has_float p w x) eqn:Hp.
    - by iApply (run_payload p runtime hold x x w Hp with "Hx Hw").
    - by iApply ("Hmethods" with "Hx Hw").
  Qed.

  Lemma realize_float :
    realizable retain -> realizable slot -> realizable indexed -> realizable box ->
    realizable parser -> realizable number_entry.
  Proof.
    intros Hr Hs Hi Hb Hp.
    have Hextract := realize_scalar runtime (float_payload fp).
    have Hfallback : realizable fallback_entry.
    { exact (realize_branch has _ parser (realize_inspect runtime (has_float p))
        (realize_chain _ _ Hextract Hb) Hp). }
    have Htest : forall k, realizable (observe k) := λ k,
      realize_inspect runtime (λ w x, flags p w x k).
    exact (realize_branch (observe ExactFloat) retain _ (Htest _) Hr
      (realize_branch (observe HasFloat) slot _ (Htest _) Hs
        (realize_branch (observe HasIndex) _ _ (Htest _) (realize_chain _ _ Hi Hb) Hfallback))).
  Qed.

  Lemma realize_double :
    realizable slot_value -> realizable indexed -> realizable fail ->
    realizable double_entry.
  Proof.
    intros Hs Hi Hf.
    have Htest : forall k, realizable (observe k) := λ k,
      realize_inspect runtime (λ w x, flags p w x k).
    exact (realize_branch has extract_entry _
      (realize_inspect runtime (has_float p)) (realize_scalar runtime (float_payload fp))
      (realize_branch (observe HasFloat) slot_value _ (Htest _) Hs
        (realize_branch (observe HasIndex) indexed fail (Htest _) Hi Hf))).
  Qed.
End Dispatch.

Section Interface.
  Context {Σ : gFunctors} {W O H E D : Type}.
  Variable p : float_methods W O E D.
  Variable parse : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition float_spec := unary_spec runtime receiver (number_float p parse).
  Definition double_spec := unary_spec runtime receiver (number_double p).

  Theorem float_refines old entry :
    exact_payload p -> exact_boxes p -> exact_inputs p parse ->
    (∀ x w, projects_float p parse old x w) ->
    float_spec entry -∗ Iris.Conversion.conversion_spec old runtime receiver AsFloat entry.
  Proof.
    intros Hp Hb Hi Hcov. apply unary_refines. intros x w.
    exact (project_float p parse old Hp Hb Hi x w (Hcov x w)).
  Qed.

  Theorem double_refines entry :
    double_covered p ->
    double_spec entry -∗ Iris.Floating.extract_spec (arithmetic p) runtime receiver FloatValue entry.
  Proof. intros Hcover. apply unary_refines. exact (project_double p Hcover). Qed.
End Interface.
