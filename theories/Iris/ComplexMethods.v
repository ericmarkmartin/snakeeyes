From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MapResult Methods CheckedMethod
  Floating ResultCheck ComplexMethods ComplexAccess.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan RootedOperation
  RootedTest LengthConversion Publication Realization ScalarLoan ResultLoan
  MapResult CheckedMethod ResultCheck UnaryRefinement.
Require SnakeEyes.Iris.Floating.

Section Interface.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E D Hdl : Type}.
  Variable p : complex_methods W Id Slot E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : Hdl -> Id -> iProp Σ.
  Definition access_spec imag := unary_spec runtime receiver (access p imag).

  Theorem access_spec_equiv imag entry :
    access_spec imag entry ⊣⊢
      Iris.Floating.extract_spec (installed p) runtime receiver (part imag) entry.
  Proof.
    exact (unary_equivalent runtime receiver (access p imag)
      (extract (installed p) (part imag)) entry (access_equiv p imag)).
  Qed.
End Interface.

Record complex_services (Σ : gFunctors) (Id E D : Type) := Services {
  get : Id -> binding Σ Id (api_result Id E);
  call : binding Σ Id (api_result Id E);
  unbind_target : binding Σ Id unit;
  wrong : binding Σ (Id * Id) (api_result (D * D) E);
  notify : binding Σ (Id * Id) (api_result unit E);
  drop : binding Σ Id unit;
  real_value : binding Σ Id (api_result D E)
}.
Arguments Services {Σ Id E D} _ _ _ _ _ _ _.
Arguments get {Σ Id E D} _.
Arguments call {Σ Id E D} _.
Arguments unbind_target {Σ Id E D} _.
Arguments wrong {Σ Id E D} _.
Arguments notify {Σ Id E D} _.
Arguments drop {Σ Id E D} _.
Arguments real_value {Σ Id E D} _.

Section Conversion.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E D : Type}.
  Variable p : complex_methods W Id Slot E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable s : complex_services Σ Id E D.
  Local Notation fp := (numbers p).
  Local Notation m := (methods p).
  Local Notation check := (checks p).
  Local Notation handle := (logical_handle hold).
  Local Notation operation := (loan_operation runtime hold scalar).
  Local Notation has_pair := (present check).

  Definition service_spec : iProp Σ :=
    (□ (getters m complex_name runtime hold (get s) ∗
      rooted_operation runtime hold (invoke m) (call s) ∗
      drop_value_spec runtime hold (unbind m) (unbind_target s) ∗
      invalid_spec check runtime hold (wrong s) ∗ warning_spec check runtime hold (notify s) ∗
      drop_value_spec runtime hold (release_complex p) (drop s) ∗
      Iris.Floating.extract_spec fp runtime handle FloatValue (real_value s)))%I.

  Definition from_real := map_entry (real_pair p) (real_value s).
  Definition validate_entry := finish_entry check runtime (wrong s) (notify s) (drop s).
  Definition convert_entry := method_entry m complex_name runtime (get s) (call s)
    (unbind_target s) validate_entry from_real.
  Definition pair_entry := branch (inspect runtime has_pair) (payload_entry check runtime) convert_entry.
  Definition access_entry imag := map_entry (component imag) pair_entry.

  Lemma implement_convert :
    exact_payload check -> after_warning check -> service_spec -∗
    operation (convert p) convert_entry.
  Proof.
    iIntros (Hex Hw) "#(Hget & Hcall & Hunbind & Hbad & Hwarn & Hdrop & Hreal)".
    iApply (implement_method m complex_name runtime hold scalar (get s) (call s)
      (unbind_target s) validate_entry from_real (validate p) (fallback p)
      with "Hget Hcall Hunbind [] []").
    - by iApply (implement_finish check runtime hold (wrong s) (notify s) (drop s)
        (release_complex p) Hex Hw with "Hwarn Hbad Hdrop").
    - iApply (map_scalar runtime hold (real_pair p) (as_double fp) (real_value s)).
      by iEval (rewrite /Iris.Floating.extract_spec scalar_equiv) in "Hreal".
  Qed.

  Lemma implement_pair :
    exact_payload check -> after_warning check -> service_spec -∗
    operation (parts p) pair_entry.
  Proof.
    iIntros (Hex Hwarn) "Hs".
    iPoseProof (implement_convert Hex Hwarn with "Hs") as "#Hconvert".
    iPoseProof (inspect_ok runtime hold has_pair) as "#Htest".
    iIntros "!>" (x w) "Hx Hw".
    iApply (run_branch runtime hold has_pair (inspect runtime has_pair) _ convert_entry
      x w _ with "Htest Hx Hw").
    iIntros "Hx Hw". unfold parts. destruct (has_pair w x) eqn:Hp.
    - by iApply (run_payload check runtime hold x x w Hp with "Hx Hw").
    - by iApply ("Hconvert" with "Hx Hw").
  Qed.

  Theorem implement_access imag :
    exact_payload check -> after_warning check -> service_spec -∗
    access_spec p runtime handle imag (access_entry imag).
  Proof.
    iIntros (Hex Hwarn) "Hs". rewrite /access_spec scalar_equiv.
    iApply (map_scalar runtime hold (component imag) (parts p) pair_entry).
    by iApply (implement_pair Hex Hwarn with "Hs").
  Qed.

  Theorem implement_extraction imag :
    exact_payload check -> after_warning check -> service_spec -∗
    Iris.Floating.extract_spec (installed p) runtime handle (part imag) (access_entry imag).
  Proof.
    rewrite -access_spec_equiv. apply implement_access.
  Qed.

  Definition complete :=
    (forall d, realizable (get s d)) /\ realizable (call s) /\
    realizable (unbind_target s) /\ realizable (wrong s) /\ realizable (notify s) /\
    realizable (drop s) /\ realizable (real_value s).

  Lemma realize_access imag : complete -> realizable (access_entry imag).
  Proof.
    intros (Hg & Hcall & Hunbind & Hbad & Hwarn & Hdrop & Hreal).
    apply realize_map, realize_branch; [apply realize_inspect|apply realize_scalar|].
    apply realize_method; [done|done|done|by apply realize_finish|by apply realize_map].
  Qed.
End Conversion.
