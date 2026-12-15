From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dispatch Number Methods MethodProbe
  HashInteger PreparedSlot MethodHash.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods MethodComparison
  MethodInvocation MethodProbe RootedOperation Publication Loan Number HashInteger.
Require SnakeEyes.Iris.PreparedSlot.

Section Hashing.
  Context {Σ : gFunctors} {W Slot S E : Type} {maximum : Z} `{Countable Id}.
  Variable profile : hash_profile W Id Slot S E maximum.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation m := (hash_methods profile).
  Local Notation domain := (limits profile).
  Local Notation model := (validation profile).
  Local Notation result := (api_result (hash_value maximum) E).
  Local Notation object := (api_result Id E).
  Local Notation target := (method_target Id).
  Local Notation receiver := (logical_handle hold).
  Local Notation operation := (binding Σ Id result).
  Local Notation refs := (success_refs hold).

  (* The failed getter branch may enter the unhashable reporter with
     a pending exception. Its replacement can release the old error. *)
  Definition unhashable_spec (report : binding Σ Id E) : iProp Σ :=
    (□ ∀ x err w, hold x -∗ runtime w err -∗ run report x (λ e,
      ∃ after, ⌜unhashable profile x err w e after⌝ ∗ hold x ∗ runtime after (Some e)))%I.

  Definition reject_binding {A} (report : binding Σ Id E) : binding Σ Id (api_result A E).
  Proof.
    refine {| run := λ x Φ, run report x (λ e, Φ (Raised e)) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Lemma implement_disabled report :
    unhashable_spec report -∗
    unary_spec runtime receiver (missing_action (disabled profile)) (reject_binding (A:=hash_value maximum) report).
  Proof.
    iIntros "#Hreport !>" (p x w) "[-> Hx] Hw".
    iApply (run_wand report with "(Hreport Hx Hw)"). iIntros (e) "H".
    iDestruct "H" as (after Hreport) "[Hx Hw]". iExists after. iSplit; last by iFrame.
    iPureIntro. by exists e.
  Qed.

  Lemma implement_unavailable report :
    unhashable_spec report -∗
    unresolved_spec runtime hold (unavailable profile)
      (reindex_binding (reject_binding report) fst).
  Proof.
    iIntros "#Hreport !>" (x err w) "Hx Hw".
    iApply (run_wand report with "(Hreport Hx Hw)"). iIntros (e) "H".
    iDestruct "H" as (after Hreport) "[Hx Hw]". iExists after. iFrame. iPureIntro. by exists e.
  Qed.

  Definition target_binding (call : binding Σ target object) (drop : binding Σ target unit)
      (report : binding Σ Id E) : binding Σ (Id * target) object :=
    dependent_binding (λ arg, if bool_decide (method_function arg.2 = none_object profile)
      then drop_then_binding drop (reject_binding report)
      else invoke_empty_binding call drop).

  Lemma implement_target call drop report :
    target_call_spec m runtime hold captured [] call -∗
    target_drop_spec m runtime captured drop -∗ unhashable_spec report -∗
    prepared_spec runtime hold captured (hash_target profile) (target_binding call drop report).
  Proof.
    iIntros "#Hcall #Hdrop #Hreport".
    iPoseProof (implement_unavailable with "Hreport") as "#Hmiss".
    iPoseProof (implement_invoke_empty m runtime hold captured
      with "Hcall Hdrop") as "#Hinvoke".
    iPoseProof (implement_drop_then m runtime hold captured
      (λ x, unavailable profile x None) drop (reject_binding report)
      with "Hdrop []") as "#Hdisabled".
    { iIntros "!>" (x w) "Hx Hw". by iApply ("Hmiss" $! x None w with "Hx Hw"). }
    iIntros "!>" (x t w) "Hx Ht Hw".
    rewrite /target_binding /dependent_binding /hash_target /run_effect /=.
    case_bool_decide; [by iApply ("Hdisabled" with "Hx Ht Hw")|by iApply ("Hinvoke" with "Hx Ht Hw")].
  Qed.

  Lemma implement_hash_probe read prepare call drop report :
    special_read_spec m runtime hold hash_name read -∗
    (□ ∀ d, prepare_spec m runtime (logical_receiver hold) captured hash_name d (prepare d)) -∗
    target_call_spec m runtime hold captured [] call -∗ target_drop_spec m runtime captured drop -∗
    unhashable_spec report -∗
    rooted_operation runtime hold (probe_hash profile)
      (probe_binding read prepare (target_binding call drop report)
        (reindex_binding (reject_binding report) fst)).
  Proof.
    iIntros "#Hr #Hp #Hcall #Hdrop #Hreport".
    iApply (implement_probe m runtime hold captured hash_name with "Hr Hp [] []").
    - by iApply (implement_target with "Hcall Hdrop Hreport").
    - by iApply (implement_unavailable with "Hreport").
  Qed.

  Lemma implement_python_hash probe finish :
    rooted_operation runtime hold (probe_hash profile) probe -∗
    finish_spec domain model runtime hold finish -∗
    unary_spec runtime receiver (python_hash profile) (chain_binding probe finish).
  Proof.
    iIntros "#Hprobe #Hfinish !>" (p x w) "[-> Hx] Hw".
    iApply (run_chain runtime probe finish x (probe_hash profile x)
      (finish_hash domain model) w _ (λ _ _, receiver x x) with "(Hprobe Hx Hw) [] []").
    - iIntros (e after _) "[Hx _]". by iFrame.
    - iIntros (obj mid _) "[Hx Ho] Hw".
      iApply (run_effect_wand with "(Hfinish Ho Hw)"). iIntros (out after _) "_". by iFrame.
  Qed.

  Definition integer_binding (entry : binding Σ Id (hash_value maximum)) : operation.
  Proof.
    refine {| run := λ x Φ, run entry x (λ h, Φ (Returned h)) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (h) "H". by iApply "Hk".
  Defined.

  Definition integer_layout :=
    forall w x, hash_lookup profile w x = Some BuiltinIntegerHash ->
      exists n, hash_payload model w x = Some n.

  Lemma implement_integer_hash entry :
    integer_layout -> builtin_spec domain model runtime hold entry -∗
    selected_spec runtime receiver (hash_lookup profile) (Some BuiltinIntegerHash)
      (builtin_hash profile) (integer_binding entry).
  Proof.
    intros Hlayout. iIntros "#Hentry !>" (p x w Hslot) "[-> Hx] Hw".
    destruct (Hlayout w x Hslot) as (n & Hn).
    iApply (run_wand entry with "(Hentry [//] Hx Hw)"). iIntros (h) "(-> & Hx & Hw)".
    iExists w. iSplit; last by iFrame. iPureIntro. by exists n.
  Qed.

  Definition handlers (python : operation) (builtin : binding Σ Id (hash_value maximum))
      (report : binding Σ Id E) (native : S -> operation) (slot : hash_slot S) : operation :=
    match slot with
    | PythonHash => python
    | BuiltinIntegerHash => integer_binding builtin
    | DisabledHash => reject_binding report
    | NativeHash s => native s
    end.

  Definition native_spec (native : S -> operation) : iProp Σ :=
    (□ ∀ s, selected_spec runtime receiver (hash_lookup profile) (Some (NativeHash s))
      (native_hash profile s) (native s))%I.

  Definition hash_binding
      (inspect : binding Σ Id (option (prepared_slot (hash_slot S))))
      (start : binding Σ Id (api_result unit E)) (read : binding Σ Id (option (hash_slot S)))
      python builtin report native : operation :=
    let table := handlers python builtin report native in
    let fallback := reject_binding report in
    Iris.PreparedSlot.slot_binding inspect
      (Iris.PreparedSlot.dispatch_handler table start
        (Iris.PreparedSlot.slot_binding read table fallback)) fallback.

  (* A missing slot on an unready type first runs its initialization
     protocol. The second read uses the resulting world. *)
  Lemma implement_hash {P} (argument : P -> Id -> iProp Σ) resolve
      inspect start read python builtin report native :
    integer_layout ->
    loan_spec runtime argument hold resolve -∗
    Iris.PreparedSlot.slot_read_spec runtime receiver (resolve_hash profile) inspect -∗
    Iris.PreparedSlot.prepare_spec runtime receiver (hash_lookup profile)
      (type_ready profile) (prepare_type profile) start -∗
    Iris.PreparedSlot.slot_read_spec runtime receiver (hash_lookup profile) read -∗
    unary_spec runtime receiver (python_hash profile) python -∗
    builtin_spec domain model runtime hold builtin -∗ unhashable_spec report -∗
    native_spec native -∗
    generic_hash_spec maximum runtime argument (resolve_hash profile)
      (disabled profile) (invoke_hash profile)
      (loan_binding resolve (hash_binding inspect start read python builtin report native)).
  Proof.
    intros Hlayout. iIntros "#Hloan #Hi #Hstart #Hread #Hpython #Hbuiltin #Hreport #Hnative".
    iPoseProof (implement_disabled with "Hreport") as "#Hdisabled".
    iApply (implement_loan with "Hloan []").
    iApply (Iris.PreparedSlot.implement_prepared runtime receiver
      (hash_lookup profile) (type_ready profile) (prepare_type profile)
      (disabled profile) (hash_handler profile)
      with "Hi Hstart Hread [] []").
    - iIntros "!>" ([| | |s]).
      + by iApply (select_unary with "Hpython").
      + by iApply (implement_integer_hash builtin Hlayout with "Hbuiltin").
      + by iApply (select_unary with "Hdisabled").
      + by iApply "Hnative".
    - by iApply (select_unary with "Hdisabled").
  Qed.
End Hashing.
