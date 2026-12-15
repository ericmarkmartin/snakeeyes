From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Protocol Iteration IteratorObjects
  IteratorDispatch Methods MethodProbe MethodIteration.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods MethodComparison
  MethodInvocation MethodProbe RootedOperation Publication OperatorPhase IteratorDispatch IteratorNext.

Section Methods.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : iterator_methods W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation result := (api_result Id E).
  Local Notation target := (method_target Id).
  Local Notation entry := (binding Σ Id result).
  Local Notation ready := (binding Σ (Id * target) result).
  Local Notation unresolved := (binding Σ (Id * option E) result).
  Local Notation rooted := (rooted_operation runtime hold).
  Local Notation missed := (unresolved_spec runtime hold).
  Local Notation prepared := (prepared_spec runtime hold captured).
  Local Notation fallback := (probe_sequence methods protocol).
  Local Notation absent := (not_iterable protocol).
  Local Notation missing := (missing_iteration protocol).
  Local Notation clear := (clear_iter_lookup protocol).
  Local Notation construct x := (create_iterator (sequence_objects protocol) (ByIndex x)).

  Variable read : list Z -> binding Σ Id (option Id).
  Variable prepare : list Z -> Id -> binding Σ Id (api_result target E).
  Variable call : binding Σ target result.
  Variable drop : binding Σ target unit.
  Local Notation lookup key := (special_read_spec methods runtime hold key (read key)).
  Local Notation prepare_at key := (□ ∀ d,
    prepare_spec methods runtime (logical_receiver hold) captured key d (prepare key d))%I.
  Local Notation invoke := (target_call_spec methods runtime hold captured [] call).
  Local Notation release := (target_drop_spec methods runtime captured drop).
  Local Notation run_empty := (invoke_empty_binding call drop).

  Definition sequence_probe_binding construct_entry fail :=
    probe_binding (read getitem_name) (prepare getitem_name)
      (drop_then_binding drop construct_entry) fail.

  Lemma implement_sequence_probe construct_entry fail :
    lookup getitem_name -∗ prepare_at getitem_name -∗ release -∗
    rooted (λ x, construct x) construct_entry -∗ missed absent fail -∗
    rooted fallback (sequence_probe_binding construct_entry fail).
  Proof.
    iIntros "#Hread #Hprepare #Hdrop #Hmake #Hfail".
    iApply (implement_probe methods runtime hold captured getitem_name
      (drop_then methods (λ x, construct x)) absent _ _ _ _
      with "Hread Hprepare [] Hfail").
    by iApply (implement_drop_then with "Hdrop Hmake").
  Qed.

  Definition lookup_clear_spec (dismiss : binding Σ E unit) : iProp Σ :=
    (□ ∀ e w, runtime w (Some e) -∗
      run dismiss e (λ _, ∃ after, ⌜clear e w after⌝ ∗ runtime after None))%I.

  Definition resume_binding (dismiss : binding Σ E unit) (probe : entry) : unresolved.
  Proof.
    refine {| run := λ a Φ, match a.2 with
      | Some e => run dismiss e (λ _, run probe a.1 Φ)
      | None => run probe a.1 Φ
      end |}.
    iIntros ([x [e|]] Φ Ψ) "H Hk".
    - iApply (run_wand dismiss with "H"). iIntros (u) "H". by iApply (run_wand with "H Hk").
    - by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_resume dismiss probe :
    lookup_clear_spec dismiss -∗ rooted fallback probe -∗
    missed (resume_sequence methods protocol) (resume_binding dismiss probe).
  Proof.
    iIntros "#Hclear #Hprobe !>" (x [e|] w) "Hx Hw".
    - iApply (run_wand dismiss with "(Hclear Hw)"). iIntros (u) "H".
      iDestruct "H" as (mid Hclear) "Hw". iApply (run_wand probe with "(Hprobe Hx Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hrefs Hw]".
      iExists after. iFrame. iPureIntro. by exists mid.
    - by iApply ("Hprobe" with "Hx Hw").
  Qed.

  Definition disabled_binding (fail : unresolved) : ready :=
    drop_then_binding drop (reindex_binding fail (λ x, (x,None))).

  Definition iter_ready_binding fail : ready :=
    dependent_binding (λ a : Id * target,
      if bool_decide (method_function a.2 = none_value protocol)
      then disabled_binding fail else run_empty).

  Lemma implement_iter_ready fail :
    invoke -∗ release -∗ missed absent fail -∗
    prepared (iter_ready methods protocol) (iter_ready_binding fail).
  Proof.
    iIntros "#Hcall #Hdrop #Hfail".
    iPoseProof (implement_invoke_empty methods runtime hold captured call drop
      with "Hcall Hdrop") as "#Hrun".
    iAssert (prepared (drop_then methods (λ x, absent x None)) (disabled_binding fail)) as "#Hnone".
    { iApply (implement_drop_then methods runtime hold captured (λ x, absent x None)
        drop (reindex_binding fail (λ x, (x,None))) with "Hdrop []").
      iIntros "!>" (x w) "Hx Hw". by iApply ("Hfail" with "Hx Hw"). }
    iIntros "!>" (x t w) "Hx Ht Hw".
    rewrite /run_effect /iter_ready /iter_ready_binding /dependent_binding /=.
    case_bool_decide; [by iApply ("Hnone" with "Hx Ht Hw")|by iApply ("Hrun" with "Hx Ht Hw")].
  Qed.

  Definition iter_method_binding fail dismiss probe :=
    probe_binding (read iter_name) (prepare iter_name)
      (iter_ready_binding fail) (resume_binding dismiss probe).

  Lemma implement_python_iter fail dismiss probe :
    lookup iter_name -∗ prepare_at iter_name -∗ invoke -∗ release -∗
    missed absent fail -∗ lookup_clear_spec dismiss -∗ rooted fallback probe -∗
    rooted (python_iter methods protocol) (iter_method_binding fail dismiss probe).
  Proof.
    iIntros "#Hread #Hprepare #Hcall #Hdrop #Hfail #Hclear #Hprobe".
    iApply (implement_probe methods runtime hold captured iter_name
      (iter_ready methods protocol) (resume_sequence methods protocol) _ _ _ _
      with "Hread Hprepare [] []").
    - by iApply (implement_iter_ready with "Hcall Hdrop Hfail").
    - by iApply (implement_resume with "Hclear Hprobe").
  Qed.

  Definition async_binding key fail :=
    probe_binding (read key) (prepare key) run_empty fail.

  Lemma implement_async_method key fail :
    lookup key -∗ prepare_at key -∗ invoke -∗ release -∗ missed (missing key) fail -∗
    rooted (async_method methods protocol key) (async_binding key fail).
  Proof.
    iIntros "#Hread #Hprepare #Hcall #Hdrop #Hfail".
    iApply (implement_probe methods runtime hold captured key
      (invoke_empty methods) (missing key) _ _ _ _ with "Hread Hprepare [] Hfail").
    by iApply (implement_invoke_empty with "Hcall Hdrop").
  Qed.

  Definition next_miss_binding (fail : entry) : unresolved.
  Proof.
    refine {| run := λ a Φ, match a.2 with
      | Some e => Φ (Raised e)
      | None => run fail a.1 Φ
      end |}.
    iIntros ([x [e|]] Φ Ψ) "H Hk"; [by iApply "Hk"|by iApply (run_wand with "H Hk")].
  Defined.

  Definition next_method_binding fail :=
    probe_binding (read next_name) (prepare next_name) run_empty (next_miss_binding fail).

  Lemma implement_next_value fail :
    lookup next_name -∗ prepare_at next_name -∗ invoke -∗ release -∗
    rooted (λ x, missing next_name x None) fail -∗
    rooted (python_next_value methods protocol) (next_method_binding fail).
  Proof.
    iIntros "#Hread #Hprepare #Hcall #Hdrop #Hfail".
    iApply (implement_probe methods runtime hold captured next_name (invoke_empty methods)
      (next_missing protocol) _ _ _ _ with "Hread Hprepare [] []").
    - by iApply (implement_invoke_empty with "Hcall Hdrop").
    - iIntros "!>" (x [e|] w) "Hx Hw".
      + iExists w. by iFrame.
      + by iApply ("Hfail" with "Hx Hw").
  Qed.

  Lemma implement_python_next has value :
    rooted (python_next_value methods protocol) value -∗
    next_entry_spec runtime (logical_handle hold) hold has (python_next methods protocol)
      (chain_binding value (pure_binding (@Some Id))).
  Proof.
    iIntros "#H !>" (p x w _) "[-> Hx] Hw".
    iApply (run_chain runtime value (pure_binding (@Some Id)) x
      (python_next_value methods protocol x) (λ v, succeed (Some v)) w
      (λ out _, hold x ∗ success_refs hold out)%I with "(H Hx Hw) []").
    - iIntros (e mid _) "[Hx _]". by iFrame.
    - iIntros (v mid _) "[Hx Hv] Hw". iExists mid. by iFrame.
  Qed.
End Methods.

Section Installed.
  Context {Σ : gFunctors} `{Countable Id} {W Slot S E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : iterator_methods W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable kind : iteration_kind.
  Variable select : iteration_kind -> W -> Id -> option (iteration_handler S).
  Variable native : iteration_kind -> S -> Id -> effect W Id E.
  Local Notation installed := (python_iteration methods protocol select native).
  Local Notation result := (api_result Id E).
  Local Notation entry := (binding Σ Id result).
  Local Notation chosen := (iterator_choice installed kind).

  Definition iterator_entries (python : entry) (others : S -> entry) handler :=
    match handler with PythonIteration => python | NativeIteration s => others s end.

  Lemma install_iterator_methods python others :
    rooted_operation runtime hold (python_iterator methods protocol kind) python -∗
    (□ ∀ s x w, ⌜chosen x w = IterMethod (NativeIteration s)⌝ -∗
      hold x -∗ runtime w None -∗ run_effect runtime (others s) x (native kind s x) w
        (λ out _, hold x ∗ success_refs hold out)) -∗
    iterator_slot_spec installed kind runtime hold (iterator_entries python others).
  Proof.
    iIntros "#Hpython #Hnative !>" ([|s] x w Hslot) "Hx Hw".
    - by iApply ("Hpython" with "Hx Hw").
    - by iApply ("Hnative" with "[//] Hx Hw").
  Qed.

  Variable choose : W -> Id -> iteration_handler S.
  Variable advance : S -> Id -> effect W (option Id) E.
  Local Notation has := (features (sequence_objects protocol)).
  Local Notation check x w := (supports CheckIterator (has w x) = true).
  Local Notation step := (binding Σ Id (api_result (option Id) E)).
  Local Notation spec := (next_entry_spec runtime (logical_handle hold) hold has).

  Definition advance_binding (read : binding Σ Id (iteration_handler S))
      (python : step) (others : S -> step) : step.
  Proof.
    refine {| run := λ x Φ, run read x (λ handler, run
      (match handler with PythonIteration => python | NativeIteration s => others s end) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (handler) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma install_advance read python others :
    (□ ∀ x w, ⌜check x w⌝ -∗ hold x -∗ runtime w None -∗ run read x (λ handler,
      ⌜handler = choose w x⌝ ∗ hold x ∗ runtime w None)) -∗
    spec (python_next methods protocol) python -∗
    (□ ∀ s x w, ⌜check x w⌝ -∗ ⌜choose w x = NativeIteration s⌝ -∗
      hold x -∗ runtime w None -∗ run_effect runtime (others s) x (advance s x) w
        (λ out _, hold x ∗ success_refs (accepted_ref hold) out)) -∗
    spec (selected_advance methods protocol choose advance) (advance_binding read python others).
  Proof.
    iIntros "#Hread #Hpython #Hnative !>" (p x w Hiter) "[-> Hx] Hw".
    iApply (run_wand read with "(Hread [//] Hx Hw)"). iIntros (tag) "(-> & Hx & Hw)".
    rewrite /run_effect /selected_advance. destruct (choose w x) as [|s] eqn:Htag.
    - iApply ("Hpython" $! x x w with "[//] [Hx] Hw"). by iFrame.
    - iApply (run_effect_wand with "(Hnative [//] [//] Hx Hw)").
      iIntros (out after _) "[Hx Hrefs]". by iFrame.
  Qed.
End Installed.
