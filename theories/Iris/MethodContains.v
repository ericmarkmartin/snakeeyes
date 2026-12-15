From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Search IterSearch Methods MethodProbe MethodContains.
From SnakeEyes.Iris Require Import Contract Effects Publication Methods LengthConversion
  MethodInvocation ItemCalls Loan Search Scan.

Section Contains.
  Context {Σ : gFunctors} {W Slot C S E : Type} `{Countable Id}.
  Variable limit : Z.
  Variable methods : method_model W Id Slot E.
  Variable p : membership_protocol W Id C S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation target := (method_target Id).
  Local Notation receiver := (logical_handle hold).
  Local Notation result := (api_result bool E).
  Local Notation entry := (binding Σ (Id * Id) result).
  Local Notation ref := (api_result Id E).
  Local Notation unary := (binding Σ Id result).
  Local Notation base := (fallback_search p).
  Local Notation iter := (iter_contains limit base).
  Local Notation method := (python_contains limit methods p).
  Local Notation slot := (membership_slot p).
  Local Notation spec := (item_call_spec runtime hold hold no_loan).

  Variable call : Id -> binding Σ target ref.
  Variable drop : binding Σ target unit.
  Variable truth : unary.
  Variable release : binding Σ Id unit.
  Variable disabled : unary.

  Definition ready_binding (x key : Id) : binding Σ target result.
  Proof.
    refine {| run := λ t Φ,
      if bool_decide (method_function t = none_singleton p)
      then run drop t (λ _, run disabled x Φ)
      else run (chain_binding (cleanup_binding (call key) drop)
          (cleanup_binding truth release)) t Φ |}.
    iIntros (t Φ Ψ) "H Hk". case_bool_decide.
    - iApply (run_wand drop with "H"). iIntros (u) "H". by iApply (run_wand with "H Hk").
    - by iApply (run_wand with "H Hk").
  Defined.

  Definition ready_spec : iProp Σ :=
    (□ ∀ x key t w, hold x -∗ hold key -∗ captured t -∗ runtime w None -∗
      run_effect runtime (ready_binding x key) t (contains_ready methods p key x t) w
        (λ _ _, hold x ∗ hold key))%I.

  Lemma implement_ready :
    (□ ∀ key, target_call_spec methods runtime hold captured [key] (call key)) -∗
    target_drop_spec methods runtime captured drop -∗
    unary_spec runtime receiver (membership_truth p) truth -∗
    drop_value_spec runtime hold (release_answer p) release -∗
    unary_spec runtime receiver (λ x, reject (disabled_container p x)) disabled -∗
    ready_spec.
  Proof.
    iIntros "#Hcall #Hdrop #Htruth #Hrelease #Hdisabled !>" (x key t w) "Hx Hkey Ht Hw".
    rewrite /run_effect /ready_binding /contains_ready /=. case_bool_decide.
    - iApply (run_wand drop with "(Hdrop Ht Hw)"). iIntros (u) "H".
      iDestruct "H" as (mid Hdrop) "Hw".
      iApply (run_unary _ _ _ disabled x x mid with "Hdisabled [Hx] Hw"); first by iFrame.
      iIntros (out after Hfail) "[_ Hx] Hw".
      iExists after. iFrame. iPureIntro. by exists mid.
    - iPoseProof (call_and_release methods runtime hold captured [key] (call key) drop t w
        with "(Hcall) Hdrop Ht [Hkey] Hw") as "H"; first by iFrame.
      iApply (run_wand (cleanup_binding (call key) drop) with "H").
      iIntros (raw) "H". iDestruct "H" as (mid Hraw) "([[Hkey _] Hvalue] & Hw)".
      destruct raw as [v|e].
      + iApply (run_unary _ _ _ truth v v mid with "Htruth [Hvalue] Hw"); first by iFrame.
        iIntros (out first Htruth) "[_ Hv] Hw".
        iApply (run_wand release with "(Hrelease Hv Hw)"). iIntros (u) "H".
        iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
        iPureIntro. exists (Returned v), mid. split; first done. by exists first.
      + iExists mid. iFrame. iPureIntro. by exists (Raised e), mid.
  Qed.

  Definition method_binding (read : binding Σ Id (option Id))
      (prepare : Id -> binding Σ Id (api_result target E)) (fallback : entry) : entry.
  Proof.
    refine {| run := λ a Φ, run read a.1 (λ selected, match selected with
    | Some d => run (chain_binding (prepare d) (ready_binding a.1 a.2)) a.1 Φ
    | None => run fallback a Φ
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([d|]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  (* A failed getter propagates, unlike a truly absent descriptor. *)
  Lemma implement_python_contains read prepare fallback :
    special_read_spec methods runtime hold contains_name read -∗
    (□ ∀ d, prepare_spec methods runtime receiver captured contains_name d (prepare d)) -∗
    ready_spec -∗ spec iter fallback -∗ spec method (method_binding read prepare fallback).
  Proof.
    iIntros "#Hread #Hprepare #Hready #Hfallback !>" (x key w) "Hx Hkey Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (selected) "(%Hlookup & Hx & Hw)".
    rewrite /run_effect /python_contains /probe_method -Hlookup. destruct selected as [d|].
    - iPoseProof ("Hprepare" $! d x x w with "[] [Hx] Hw") as "H";
        [by iPureIntro; symmetry|by iFrame|].
      iApply (run_wand (prepare d) with "H"). iIntros (raw) "H".
      iDestruct "H" as (mid Hprep) "([[_ Hx] Ht] & Hw)". destruct raw as [t|e].
      + iApply (run_wand (ready_binding x key) with "(Hready Hx Hkey Ht Hw)").
        iIntros (out) "H". iDestruct "H" as (after Hcall) "[[Hx Hkey] Hw]".
        iExists after. iFrame. iSplit; last by destruct out.
        iPureIntro. by exists (Returned t), mid.
      + iExists mid. iFrame. iPureIntro. by exists (Raised e), mid.
    - by iApply ("Hfallback" with "Hx Hkey Hw").
  Qed.

  Local Notation tag := (λ x (_ : Id) w, slot w x).
  Definition handlers (python : entry) (native : S -> entry) (fallback : entry) choice :=
    match choice with
    | Some PythonContains => python
    | Some (NativeContains s) => native s
    | None => fallback
    end.

  Lemma implement_membership read python native fallback :
    item_choice_spec runtime hold hold tag read -∗ spec method python -∗
    (□ ∀ s, selected_item_spec runtime hold hold no_loan tag
      (native_contains p s) (Some (NativeContains s)) (native s)) -∗
    spec iter fallback -∗
    spec (invoke_membership limit methods p)
      (item_selection read (handlers python native fallback)).
  Proof.
    iIntros "#Hread #Hpython #Hnative #Hfallback".
    iApply (implement_selection runtime hold hold no_loan tag
      (contains_handler limit methods p) read (handlers python native fallback) with "Hread []").
    iIntros "!>" ([[|s]|]).
    - by iApply (selected_item with "Hpython").
    - by iApply "Hnative".
    - by iApply (selected_item with "Hfallback").
  Qed.

  Context {Handle : Type}.
  Variable receive : Handle -> Id -> iProp Σ.
  Local Notation model := (membership_search limit methods p).

  Lemma export_membership op resolve read membership fallback :
    loan_spec runtime receive hold resolve -∗
    item_choice_spec runtime hold hold (λ x (_ : Id) w, use_contains model op w x) read -∗
    spec (invoke_membership limit methods p) membership -∗
    item_call_spec runtime hold hold no_loan (iter_search limit base op) fallback -∗
    search_spec limit model runtime receive op
      (loan_binding (pair_binding resolve resolve) (search_binding read membership fallback)).
  Proof.
    iIntros "Hresolve Hread Hmembership Hfallback".
    iApply (export_search limit model op runtime hold receive with "Hresolve [Hread Hmembership Hfallback]").
    iApply (Scan.implement_dispatch limit base op runtime hold
      (has_contains p) (invoke_membership limit methods p) with "Hread [Hmembership] Hfallback").
    by iApply (selected_item with "Hmembership").
  Qed.
End Contains.
