From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodProbe
  BindTarget MethodArithmetic IntegralMethods TruncMethod.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods Loan
  RootedOperation MethodComparison MethodInvocation MethodProbe Consumption
  Realization RealizeEffects.

Section Bindings.
  Context {Σ : gFunctors} {Id E : Type}.
  Local Notation target := (method_target Id).
  Local Notation result := (api_result Id E).
  Variable warn : binding Σ target (api_result unit E).
  Variable call : binding Σ target result.
  Variable drop : binding Σ target unit.
  Variable finish input : binding Σ Id result.

  Definition warn_then_call :=
    dependent_binding (λ t, chain_binding warn (reindex_binding call (λ _, t))).
  Definition finish_target :=
    chain_binding (cleanup_binding warn_then_call drop) finish.
  Definition on_miss : binding Σ (Id * option E) result.
  Proof.
    refine {| run := λ a Φ, match a.2 with
    | Some e => Φ (Raised e)
    | None => run input a.1 Φ end |}.
    iIntros ([x [e|]] Φ Ψ) "H Hk"; [by iApply "Hk"|by iApply (run_wand with "H Hk")].
  Defined.

  Variable read : binding Σ Id (option Id).
  Variable get : Id -> binding Σ Id result.
  Definition capture d := chain_binding (get d) (pure_binding (λ f, Target f None)).
  Definition other_entry :=
    probe_binding read capture (reindex_binding finish_target snd) on_miss.

  Lemma realize_finish_target :
    realizable warn -> realizable call -> realizable drop -> realizable finish ->
    realizable finish_target.
  Proof.
    intros Hw Hc Hd Hf. apply realize_chain; last done. apply realize_cleanup; last done.
    intros t Φ. unfold warn_then_call. cbn [dependent_binding run].
    exact (realize_chain warn (reindex_binding call (λ _, t)) Hw
      (realize_reindex _ _ Hc) t Φ).
  Qed.

  Lemma realize_other :
    realizable read -> (forall d, realizable (get d)) ->
    realizable warn -> realizable call -> realizable drop ->
    realizable finish -> realizable input -> realizable other_entry.
  Proof.
    iIntros (Hr Hg Hw Hc Hd Hf Hi x Φ) "H".
    iMod (Hr x _ with "H") as ([d|]) "H"; last by iApply (Hi x).
    iMod (Hg d x _ with "H") as ([f|e]) "H".
    - by iApply (realize_finish_target Hw Hc Hd Hf (Target f None)).
    - by iExists (Raised e).
  Qed.
End Bindings.

Section Implementation.
  Context {Σ : gFunctors} {W Slot E : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable p : integral_methods W Id E.
  Variable warning : method_target Id -> effect W unit E.
  Variable input : Id -> effect W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation bound := (bind_descriptors methods).
  Local Notation borrowed := (rooted_operation runtime hold).
  Local Notation target := (method_target Id).

  Lemma implement_python_int missing entry :
    invocation_spec runtime hold (invoke_or methods int_name (λ x, reject (missing x))) entry -∗
    borrowed (python_int methods missing) (reindex_binding entry (λ x, (x,[]))).
  Proof.
    iIntros "#H !>" (x w) "Hx Hw".
    iPoseProof ("H" $! x [] w with "Hx [] Hw") as "Hrun"; first done.
    iApply (run_effect_wand with "Hrun"). by iIntros (out after _) "[Hx [_ Hv]]"; iFrame.
  Qed.

  Definition trunc_warning_spec (warn : binding Σ target (api_result unit E)) : iProp Σ :=
    (□ ∀ t w, captured t -∗ runtime w None -∗
      run_effect runtime warn t (warning t) w (λ _ _, captured t))%I.

  Lemma implement_warn_call warn call :
    trunc_warning_spec warn -∗ target_call_spec methods runtime hold captured [] call -∗
    loan_operation runtime captured hold
      (λ t, chain (warning t) (λ _, invoke_target methods [] t)) (warn_then_call warn call).
  Proof.
    iIntros "#Hwarn #Hcall !>" (t w) "Ht Hw".
    iApply (run_chain runtime warn (reindex_binding call (λ _, t)) t (warning t)
      (λ _, invoke_target methods [] t) w _ _ with "(Hwarn Ht Hw)").
    - by iIntros (e mid _) "$".
    - iIntros ([] mid _) "Ht Hw".
      iPoseProof ("Hcall" $! t mid with "Ht [] Hw") as "H"; first done.
      iApply (run_effect_wand with "H"). by iIntros (out after _) "[Ht [_ Hv]]"; iFrame.
  Qed.

  Lemma implement_target warn call drop finish :
    trunc_warning_spec warn -∗ target_call_spec methods runtime hold captured [] call -∗
    target_drop_spec methods runtime captured drop -∗
    consuming runtime hold hold (truncated p) finish -∗
    prepared_spec runtime hold captured (trunc_ready methods p warning)
      (reindex_binding (finish_target warn call drop finish) snd).
  Proof.
    iIntros "#Hwarn #Hcall #Hdrop #Hfinish !>" (x t w) "Hx Ht Hw".
    iPoseProof (consume_release runtime captured hold
      (λ t, chain (warning t) (λ _, invoke_target methods [] t)) (warn_then_call warn call)
      (drop_target methods) drop with "[ ] Hdrop") as "#Hconsume".
    { by iApply (implement_warn_call with "Hwarn Hcall"). }
    iPoseProof (sequence_consumers runtime captured hold hold _ _
      (warned_call methods warning) (truncated p) with "Hconsume Hfinish") as "#Htarget".
    by iApply (run_effect_frame with "Hx (Htarget Ht Hw)").
  Qed.

  Lemma implement_miss parse :
    borrowed input parse -∗ unresolved_spec runtime hold (trunc_absent input) (on_miss parse).
  Proof.
    iIntros "#H !>" (x [e|] w) "Hx Hw"; last by iApply ("H" with "Hx Hw").
    iExists w. by iFrame.
  Qed.

  Theorem implement_other read get warn call drop finish parse :
    special_read_spec methods runtime hold trunc_name read -∗
    (□ ∀ d, getter_spec methods runtime (logical_receiver hold) hold trunc_name d (get d)) -∗
    (□ ∀ f, hold f -∗ captured (Target f None)) -∗
    trunc_warning_spec warn -∗ target_call_spec methods runtime hold captured [] call -∗
    target_drop_spec methods runtime captured drop -∗
    consuming runtime hold hold (truncated p) finish -∗ borrowed input parse -∗
    borrowed (other_input methods p warning input)
      (other_entry warn call drop finish parse read get).
  Proof.
    iIntros "#Hread #Hget #Hcapture #Hwarn #Hcall #Hdrop #Hfinish #Hparse".
    iApply (implement_probe bound runtime hold captured trunc_name
      (trunc_ready methods p warning) (trunc_absent input) read (capture get)
      (reindex_binding (finish_target warn call drop finish) snd) (on_miss parse)
      with "Hread [] [] []").
    - iIntros "!>" (d). iApply (prepare_via_getter bound runtime (logical_receiver hold)
        hold captured trunc_name d (get d) with "Hcapture (Hget)"). done.
    - by iApply (implement_target with "Hwarn Hcall Hdrop Hfinish").
    - by iApply (implement_miss with "Hparse").
  Qed.
End Implementation.
