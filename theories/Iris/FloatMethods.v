From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Floating Conversion IndexedInteger
  FloatMethods.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan RootedOperation
  RootedTest Publication LengthConversion Realization RealizeEffects Consumption
  ScalarLoan ResultLoan.
Require SnakeEyes.Iris.Floating SnakeEyes.Iris.ResultCheck.

Section Methods.
  Context {Σ : gFunctors} {W O E D : Type}.
  Variable p : float_methods W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation fp := (arithmetic p).
  Local Notation m := (indices p).
  Local Notation both := (together hold hold).
  Local Notation operation := (loan_operation runtime hold).
  Local Notation validation := (loan_operation runtime both scalar).
  Local Notation result := (api_result O E).
  Local Notation raw := (api_result D E).
  Local Notation pair_flag f := (λ w (a : O * O), f p w a.2).

  Variable invoke : binding Σ O result.
  Variable reject_entry : binding Σ (O * O) raw.
  Variable warn : binding Σ (O * O) (api_result unit E).
  Variable drop : binding Σ O unit.
  Variable box : binding Σ D result.
  Local Notation drop_spec := (drop_value_spec runtime hold (release m) drop).
  Definition box_spec := consuming runtime scalar hold (boxed p) box.
  Local Notation validation_for := (checks p).
  Definition warning_spec := ResultCheck.warning_spec validation_for runtime hold warn.
  Definition invalid_spec := ResultCheck.invalid_spec validation_for runtime hold reject_entry.
  Definition payload_entry := ResultCheck.payload_entry validation_for runtime.
  Definition warning_entry := ResultCheck.warning_entry validation_for runtime warn.
  Definition nonexact_entry := ResultCheck.nonexact_entry validation_for runtime reject_entry warn.
  Definition checked_entry := ResultCheck.checked_entry validation_for runtime reject_entry warn.
  Definition transfer_entry := branch (inspect runtime (pair_flag exact))
    (pure_binding snd) (chain_binding (release_entry nonexact_entry drop) box).
  Definition double_entry := result_entry invoke (release_entry checked_entry drop).
  Definition float_entry := result_entry invoke transfer_entry.

  (* The evidence for this projection is checked in the current world.
     A warning may run before the read. *)
  Lemma run_payload {A : Type} (input : A -> iProp Σ) a tmp w :
    has_float p w tmp = true -> input a -∗ runtime w None -∗
    run_effect runtime payload_entry tmp (read p tmp) w
      (λ out _, input a ∗ success_refs scalar out).
  Proof. exact (ResultCheck.run_payload validation_for runtime input a tmp w). Qed.

  Lemma implement_nonexact :
    after_warning p -> warning_spec -∗ invalid_spec -∗
    validation (λ a, nonexact p a.1 a.2) nonexact_entry.
  Proof. exact (ResultCheck.implement_nonexact validation_for runtime hold reject_entry warn). Qed.

  Lemma implement_checked :
    exact_payload p -> after_warning p -> warning_spec -∗ invalid_spec -∗
    validation (λ a, checked p a.1 a.2) checked_entry.
  Proof. exact (ResultCheck.implement_checked validation_for runtime hold reject_entry warn). Qed.

  Theorem implement_slot_double :
    exact_payload p -> after_warning p ->
    rooted_operation runtime hold (invoke_float p) invoke -∗ warning_spec -∗ invalid_spec -∗
    drop_spec -∗ operation scalar (slot_double p) double_entry.
  Proof.
    iIntros (Hex Hstable) "Hinvoke Hwarn Hbad Hdrop".
    iApply (implement_result runtime hold hold scalar invoke (release_entry checked_entry drop)
      (invoke_float p) (λ x tmp, cleanup (release m) tmp (checked p x tmp)) with "Hinvoke").
    by iApply (ResultCheck.implement_finish validation_for runtime hold reject_entry warn
      drop (release m) Hex Hstable with "Hwarn Hbad Hdrop").
  Qed.

  Lemma implement_transfer :
    after_warning p -> warning_spec -∗ invalid_spec -∗ drop_spec -∗ box_spec -∗
    result_service runtime hold hold hold (finish_float p) transfer_entry.
  Proof.
    iIntros (Hstable) "#Hwarn #Hbad #Hdrop #Hbox !>". iIntros (x tmp w) "Hx Htmp Hw".
    iPoseProof (inspect_ok runtime both (pair_flag exact)) as "#Hseen".
    iApply (run_branch runtime both (pair_flag exact) _ (pure_binding snd)
      (chain_binding (release_entry nonexact_entry drop) box)
      (x,tmp) w _ with "Hseen [Hx Htmp] Hw"); first by iFrame.
    iIntros "[Hx Htmp] Hw". cbn [snd]. unfold finish_float.
    destruct (exact p w tmp).
    - iExists w. by iFrame.
    - iPoseProof (implement_nonexact Hstable with "Hwarn Hbad") as "#Hraw".
      iPoseProof (release_result runtime hold hold scalar nonexact_entry drop
        (nonexact p) (release m) with "Hraw Hdrop") as "#Hretire".
      iPoseProof (finish_result runtime hold hold scalar (release_entry nonexact_entry drop)
        hold box (λ x tmp, cleanup (release m) tmp (nonexact p x tmp))
        (boxed p) with "Hretire Hbox") as "#Hfinish".
      by iApply ("Hfinish" with "Hx Htmp Hw").
  Qed.

  Theorem implement_slot_float :
    after_warning p -> rooted_operation runtime hold (invoke_float p) invoke -∗
    warning_spec -∗ invalid_spec -∗ drop_spec -∗ box_spec -∗
    rooted_operation runtime hold (slot_float p) float_entry.
  Proof.
    iIntros (Hstable) "Hinvoke Hwarn Hbad Hdrop Hbox".
    iApply (implement_result runtime hold hold hold invoke transfer_entry
      (invoke_float p) (finish_float p) with "Hinvoke").
    by iApply (implement_transfer Hstable with "Hwarn Hbad Hdrop Hbox").
  Qed.

  Lemma realize_nonexact :
    realizable warn -> realizable reject_entry -> realizable nonexact_entry.
  Proof. exact (ResultCheck.realize_nonexact validation_for runtime reject_entry warn). Qed.

  Lemma realize_slot_double :
    realizable invoke -> realizable warn -> realizable reject_entry -> realizable drop ->
    realizable double_entry.
  Proof.
    intros Hi Hw Hr Hd. apply realize_result; first done.
    exact (ResultCheck.realize_finish validation_for runtime reject_entry warn drop Hw Hr Hd).
  Qed.

  Lemma realize_slot_float :
    realizable invoke -> realizable warn -> realizable reject_entry -> realizable drop ->
    realizable box -> realizable float_entry.
  Proof.
    intros Hi Hw Hr Hd Hb. apply realize_result; first done.
    apply realize_branch; [apply realize_inspect|apply realize_pure|].
    apply realize_chain; last done. apply realize_release; last done. by apply realize_nonexact.
  Qed.
End Methods.

Section Index.
  Context {Σ : gFunctors} {W O E D : Type}.
  Variable p : float_methods W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation fp := (arithmetic p).
  Local Notation m := (indices p).
  Local Notation raw := (api_result D E).
  Local Notation item := (O * Z)%type.
  Variable acquire : binding Σ O (api_result item E).
  Variable convert : binding Σ O raw.
  Variable drop : binding Σ O unit.

  Definition indexed_entry :=
    chain_binding acquire (cleanup_binding (reindex_binding convert fst)
      (reindex_binding drop fst)).

  Theorem implement_indexed :
    acquire_index_spec runtime hold (index m) acquire -∗
    Iris.Floating.extract_spec fp runtime (logical_handle hold) LongValue convert -∗
    drop_value_spec runtime hold (release m) drop -∗
    loan_operation runtime hold scalar (index_double p) indexed_entry.
  Proof.
    iIntros "Hget Hconvert #Hdrop".
    iApply (chain_consumer runtime hold (hold_index hold) scalar acquire _
      (index m) (λ a, cleanup (release m) a.1 (extract fp LongValue a.1)) with "Hget").
    iApply (consume_release runtime (hold_index hold) scalar
      (λ a, extract fp LongValue a.1) (reindex_binding convert fst)
      (λ a, release m a.1) (reindex_binding drop fst) with "[Hconvert] []").
    - iEval (rewrite /Iris.Floating.extract_spec scalar_equiv) in "Hconvert".
      iDestruct "Hconvert" as "#H". iIntros "!>" ([tmp n] w) "Htmp Hw".
      by iApply ("H" $! tmp with "Htmp Hw").
    - iIntros "!>" ([tmp n] err w) "Htmp Hw". by iApply ("Hdrop" with "Htmp Hw").
  Qed.

  Lemma realize_indexed :
    realizable acquire -> realizable convert -> realizable drop -> realizable indexed_entry.
  Proof.
    intros Ha Hc Hd. apply realize_chain; first done. apply realize_cleanup; by apply realize_reindex.
  Qed.
End Index.
