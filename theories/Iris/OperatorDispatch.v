From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorPhase OperatorDispatch.
From SnakeEyes.Iris Require Import Contract Effects Methods Operators OperatorPhase ObjectCall Publication.

Section Reachable.
  Context {Σ : gFunctors} {W A S O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable loan : iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable invoke : S -> effect W (option O) E.
  Variable fallback : effect W O E.
  Variable slots : S -> binding Σ A (api_result (option O) E).
  Variable otherwise : binding Σ A (api_result O E).
  Variable arg : A.

  (* A handler may accept only some operand types or depend on a
     previous callback. Its precondition records how it was reached. *)
  Lemma run_reachable_phase choices w :
    (□ ∀ s mid, ⌜slot_reached invoke choices w s mid⌝ -∗ loan -∗ runtime mid None -∗
      run_effect runtime (slots s) arg (invoke s) mid
        (λ out _, loan ∗ success_refs (accepted_ref hold) out)) -∗
    (□ ∀ mid, ⌜attempts invoke choices w (Returned None) mid⌝ -∗ loan -∗ runtime mid None -∗
      run_effect runtime otherwise arg fallback mid (λ out _, loan ∗ success_refs hold out)) -∗
    loan -∗ runtime w None -∗
    run_effect runtime (phase_binding slots otherwise choices) arg
      (λ start, phase invoke choices start fallback) w
      (λ out _, loan ∗ success_refs hold out)%I.
  Proof.
    revert w. induction choices as [|s rest IH]; iIntros (w) "#Hslots #Hend Harg Hw".
    - iApply (run_wand otherwise with "(Hend [] Harg Hw)"); first by iPureIntro; constructor.
      iIntros (out) "H". iDestruct "H" as (after Hrun) "[Hout Hw]".
      iExists after. iFrame. iPureIntro. by apply phase_empty.
    - iApply (run_wand (slots s) with "(Hslots [] Harg Hw)"); first by iPureIntro; apply reached_first.
      iIntros (out) "H". iDestruct "H" as (mid Hcall) "([Harg Hresult] & Hw)".
      destruct out as [[v|]|e].
      + iExists mid. iFrame. iPureIntro. by apply PhaseValue, Accepted.
      + iPoseProof (IH mid with "[] [] Harg Hw") as "Hnext".
        { iIntros "!>" (t next Ht) "Harg Hw". iApply ("Hslots" with "[] Harg Hw").
          iPureIntro. by eapply reached_later; eassumption. }
        { iIntros "!>" (next Hdeclined) "Harg Hw". iApply ("Hend" with "[] Harg Hw").
          iPureIntro. by eapply Declined; eassumption. }
        iApply (run_wand (phase_binding slots otherwise rest) with "Hnext").
        iIntros (out) "H". iDestruct "H" as (after Htail) "[Hout Hw]".
        iExists after. iFrame. iPureIntro. apply phase_step. right. right. by exists mid.
      + iExists mid. iFrame. iPureIntro. by apply PhaseError, Failed.
  Qed.
End Reachable.

Section Stages.
  Context {Σ : gFunctors} {W A X S O E T : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable loan : A -> X -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable ready : X -> W -> Prop.
  Variable stage : dispatch_stage W X T S O E.

  Definition operator_entry_spec (action : X -> effect W O E)
      (entry : binding Σ A (api_result O E)) : iProp Σ :=
    (□ ∀ arg x w, ⌜ready x w⌝ -∗ loan arg x -∗ runtime w None -∗
      run_effect runtime entry arg (action x) w
        (λ out _, loan arg x ∗ success_refs hold out))%I.

  Definition selector_spec (read : binding Σ A T) : iProp Σ :=
    (□ ∀ arg x w, ⌜ready x w⌝ -∗ loan arg x -∗ runtime w None -∗
      run read arg (λ tag, ⌜tag = select_tag stage x w⌝ ∗ loan arg x ∗ runtime w None))%I.

  Definition selected_slots_spec (slots : S -> binding Σ A (api_result (option O) E)) : iProp Σ :=
    (□ ∀ arg x s w, ⌜at_slot stage ready x s w⌝ -∗ loan arg x -∗ runtime w None -∗
      run_effect runtime (slots s) arg (invoke_slot stage x s) w
        (λ out _, loan arg x ∗ success_refs (accepted_ref hold) out))%I.

  Definition stage_binding (read : binding Σ A T)
      (slots : S -> binding Σ A (api_result (option O) E))
      (next : T -> binding Σ A (api_result O E)) : binding Σ A (api_result O E).
  Proof.
    refine {| run := λ arg Φ, run read arg (λ tag,
      run (phase_binding slots (next tag) (order_slots stage tag)) arg Φ) |}.
    iIntros (arg Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (tag) "H". by iApply (run_wand with "H Hk").
  Defined.
End Stages.

Section Dispatch.
  Context {Σ : gFunctors} {W A X S O E T : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable loan : A -> X -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable ready : X -> W -> Prop.
  Variable stage : dispatch_stage W X T S O E.

  Lemma implement_stage read slots next action :
    selector_spec runtime loan ready stage read -∗
    selected_slots_spec runtime loan hold ready stage slots -∗
    (□ ∀ tag, operator_entry_spec runtime loan hold (after_stage stage ready tag)
      (action tag) (next tag)) -∗
    operator_entry_spec runtime loan hold ready (run_stage stage action)
      (stage_binding stage read slots next).
  Proof.
    iIntros "#Hread #Hslots #Hnext !>" (arg x w Hready) "Harg Hw".
    iApply (run_wand read with "(Hread [//] Harg Hw)").
    iIntros (tag) "(-> & Harg & Hw)".
    iApply (run_reachable_phase runtime (loan arg x) hold (invoke_slot stage x)
      (action (select_tag stage x w) x) slots (next (select_tag stage x w))
      arg (choices stage x w) w with "[] [] Harg Hw").
    - iIntros "!>" (s mid Hreach) "Harg Hw".
      iApply ("Hslots" with "[] Harg Hw"). iPureIntro. by exists w.
    - iIntros "!>" (mid Hdecline) "Harg Hw".
      iApply ("Hnext" with "[] Harg Hw"). iPureIntro. by exists w.
  Qed.

  Lemma operator_publish {V H : Type} denotes (owns : H -> O -> iProp Σ)
      action entry (publish : binding Σ (api_result O E) V) :
    operator_entry_spec runtime loan hold initially action entry -∗
    publication_spec runtime hold denotes owns publish -∗
    unary_spec runtime loan action (owned_binding denotes owns (publish_binding entry publish)).
  Proof.
    iIntros "#H #Hpub !>" (arg x w) "Harg Hw".
    iApply (publish_run runtime hold denotes owns entry publish arg (action x) w
      (λ _ _, loan arg x) with "Hpub (H [//] Harg Hw)").
  Qed.

  (* A logical observer can also forget the result obligation. Use
     operator_publish when transferring an owned handle to a client. *)
  Lemma operator_public action entry :
    operator_entry_spec runtime loan hold initially action entry -∗
    unary_spec runtime loan action entry.
  Proof.
    iIntros "#H !>" (arg x w) "Harg Hw".
    iApply (run_wand entry with "(H [//] Harg Hw)"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hrun) "([Harg _] & Hw)". iExists after. by iFrame.
  Qed.
End Dispatch.


Section Binary.
  Context {Σ : gFunctors} {W H O E S : Type}.
  Variable model : operator_model W O S E.
  Variable request : binary_request.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation loan := (binary_loans receiver).
  Local Notation arg := (H * H)%type.
  Local Notation result := (api_result O E).
  Local Notation first := (binary_first model request).
  Local Notation pair := (binary_pair model request).
  Local Notation ordinary tag := (after_stage first initially tag).
  Local Notation finish tag order := (after_stage pair (ordinary tag) order).

  Definition binary_dispatch_binding
      (read_first : binding Σ arg (list S)) (read_pair : binding Σ arg (candidates S))
      (slots : S -> binding Σ arg (api_result (option O) E))
      (fallback : binding Σ arg result) :=
    stage_binding first read_first slots (λ _,
      stage_binding pair read_pair slots (λ _, fallback)).

  Lemma implement_binary read_first read_pair slots fallback :
    selector_spec runtime loan initially first read_first -∗
    selected_slots_spec runtime loan hold initially first slots -∗
    (□ ∀ tag, selector_spec runtime loan (ordinary tag) pair read_pair) -∗
    (□ ∀ tag, selected_slots_spec runtime loan hold (ordinary tag) pair slots) -∗
    (□ ∀ tag order, operator_entry_spec runtime loan hold (finish tag order)
       (binary_finish model request) fallback) -∗
    operator_entry_spec runtime loan hold initially (binary_action model request)
      (binary_dispatch_binding read_first read_pair slots fallback).
  Proof.
    iIntros "#Hfirst #Hinplace #Hpair #Hslots #Hfallback".
    iApply (implement_stage runtime loan hold initially first read_first slots
      (λ _, stage_binding pair read_pair slots (λ _, fallback))
      (λ _, run_stage pair (λ _, binary_finish model request))
      with "Hfirst Hinplace []").
    iIntros "!>" (tag).
    iApply (implement_stage runtime loan hold (ordinary tag) pair read_pair slots
      (λ _, fallback) (λ _, binary_finish model request) with "(Hpair) (Hslots) []").
    iIntros "!>" (order). by iApply "Hfallback".
  Qed.
End Binary.

Section Power.
  Context {Σ : gFunctors} {W H O E S : Type}.
  Variable model : power_model W O S E.
  Variable how : mode.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation loan := (power_loans receiver).
  Local Notation arg := (H * H * H)%type.
  Local Notation result := (api_result O E).
  Local Notation first := (power_first model how).
  Local Notation pair := (power_pair_stage model).
  Local Notation last order := (power_last model order).
  Local Notation ordinary tag := (after_stage first initially tag).
  Local Notation modulus tag order := (after_stage pair (ordinary tag) order).
  Local Notation finish tag order slot :=
    (after_stage (last order) (modulus tag order) slot).

  Definition power_dispatch_binding
      (read_first : binding Σ arg (option S)) (read_pair : binding Σ arg (candidates S))
      (read_last : candidates S -> binding Σ arg (option S))
      (slots : S -> binding Σ arg (api_result (option O) E))
      (reject : binding Σ arg result) :=
    stage_binding first read_first slots (λ _,
      stage_binding pair read_pair slots (λ order,
        stage_binding (last order) (read_last order) slots (λ _, reject))).

  Lemma implement_power read_first read_pair read_last slots reject :
    selector_spec runtime loan initially first read_first -∗
    selected_slots_spec runtime loan hold initially first slots -∗
    (□ ∀ tag, selector_spec runtime loan (ordinary tag) pair read_pair) -∗
    (□ ∀ tag, selected_slots_spec runtime loan hold (ordinary tag) pair slots) -∗
    (□ ∀ tag order, selector_spec runtime loan (modulus tag order)
      (last order) (read_last order)) -∗
    (□ ∀ tag order, selected_slots_spec runtime loan hold (modulus tag order)
      (last order) slots) -∗
    (□ ∀ tag order slot, operator_entry_spec runtime loan hold (finish tag order slot)
      (power_finish model) reject) -∗
    operator_entry_spec runtime loan hold initially (power_action model how)
      (power_dispatch_binding read_first read_pair read_last slots reject).
  Proof.
    iIntros "#Hfirst #Hinplace #Hpair #Hslots #Hlast #Hmod #Hreject".
    iAssert (operator_entry_spec runtime loan hold initially (power_stages model how)
      (power_dispatch_binding read_first read_pair read_last slots reject)) as "#Hrun".
    { iApply (implement_stage with "Hfirst Hinplace []").
      iIntros "!>" (tag).
      iApply (implement_stage with "(Hpair) (Hslots) []").
      iIntros "!>" (order).
      iApply (implement_stage with "(Hlast) (Hmod) []").
      iIntros "!>" (slot). by iApply "Hreject". }
    iIntros "!>" (a [[x y] z] w _) "Ha Hw".
    iPoseProof ("Hrun" $! a (x,y,z) w with "[//] Ha Hw") as "H".
    by iEval (rewrite power_stages_exact) in "H".
  Qed.
End Power.
