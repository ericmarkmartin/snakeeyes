From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls TypeCall.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods ItemCalls LengthConversion.

Section Creation.
  Context {Σ : gFunctors} {W O A N I E : Type} `{!EqDecision O}.
  Variable model : constructor_model W O A N I E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable frame : A -> iProp Σ.
  Local Notation args := (O * A)%type.
  Local Notation result := (api_result O E).
  Local Notation entry := (binding Σ args result).
  Local Notation status := (api_result unit E).
  Local Notation refs := (success_refs hold).
  Local Notation types := (constructor_types model).
  Local Notation create := (invoke_creator model).
  Local Notation init := (invoke_initializer model).
  Local Notation release := (release_created model).
  Local Notation choice := (creation_choice model).
  Local Notation selected := (selected_item_spec runtime hold frame hold choice).
  Local Notation step := (creation_step model).

  (* An initializer slot only needs to work on the instances that
     actually select it. The selection sees the result of the creator. *)
  Definition initializer_spec i (call : binding Σ args status) : iProp Σ :=
    (□ ∀ obj a w, ⌜initializer_slot model w (actual_type types w obj) = Some i⌝ -∗
      hold obj -∗ frame a -∗ runtime w None -∗
      run_effect runtime call (obj,a) (init i obj a) w (λ _ _, hold obj ∗ frame a))%I.

  Lemma select_initializer i call :
    item_call_spec runtime hold frame no_loan (init i) call -∗ initializer_spec i call.
  Proof.
    iIntros "#H !>" (obj a w _) "Ho Ha Hw".
    iApply (run_effect_wand with "(H Ho Ha Hw)"). iIntros (out after _) "($ & $ & _)".
  Qed.

  Variable select : binding Σ (O * O) (option I).
  Variable initialize : I -> binding Σ args status.
  Variable drop : binding Σ O unit.
  Local Notation choose_spec := (item_choice_spec runtime hold hold (choose_initializer model) select).
  Local Notation init_spec := (□ ∀ i, initializer_spec i (initialize i))%I.
  Local Notation drop_spec := (drop_value_spec runtime hold release drop).

  Definition finish_binding (cls : O) (a : A) : binding Σ O result.
  Proof.
    refine {| run := λ obj Φ, run select (cls,obj) (λ slot, match slot with
    | None => Φ (Returned obj)
    | Some i => run (initialize i) (obj,a) (λ out, match out with
      | Returned _ => Φ (Returned obj)
      | Raised e => run drop obj (λ _, Φ (Raised e))
      end)
    end) |}.
    iIntros (obj Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([i|]) "H"; last by iApply "Hk". iApply (run_wand with "H").
    iIntros ([u|e]) "H"; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
  Defined.

  (* On success the creator's own reference is transferred to the
     caller. Only initializer failure consumes that reference here. *)
  Lemma run_finish cls a obj w :
    choose_spec -∗ init_spec -∗ drop_spec -∗
    hold cls -∗ frame a -∗ hold obj -∗ runtime w None -∗
    run_effect runtime (finish_binding cls a) obj (finish_creation model cls a obj) w
      (λ out _, hold cls ∗ frame a ∗ refs out).
  Proof.
    iIntros "#Hselect #Hinitialize #Hdrop Hcls Ha Ho Hw".
    iApply (run_wand select with "(Hselect Hcls Ho Hw)").
    iIntros (slot) "(-> & Hcls & Ho & Hw)". rewrite /finish_creation.
    destruct (choose_initializer model cls obj w) as [i|] eqn:Hchoice; last first.
    { iExists w. by iFrame. }
    have Hslot : initializer_slot model w (actual_type types w obj) = Some i.
    { rewrite /choose_initializer in Hchoice.
      by destruct (actual_instance model cls obj w); last discriminate. }
    iApply (run_wand (initialize i) with "(Hinitialize [//] Ho Ha Hw)").
    iIntros (out) "H". iDestruct "H" as (mid Hinit) "[[Ho Ha] Hw]".
    destruct out as [[]|e].
    - iExists mid. iFrame. iPureIntro. by exists (Returned tt), mid.
    - iApply (run_wand drop with "(Hdrop Ho Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
      iPureIntro. by exists (Raised e), mid.
  Qed.

  Definition construct_binding (make : entry) : entry :=
    dependent_binding (λ p, chain_binding make (finish_binding p.1 p.2)).

  Lemma implement_construct n make :
    selected (create n) (Construct n) make -∗
    choose_spec -∗ init_spec -∗ drop_spec -∗
    selected (step (Construct n)) (Construct n) (construct_binding make).
  Proof.
    iIntros "#Hnew #Hselect #Hinit #Hdrop !>" (cls a w Hselected) "Hcls Ha Hw".
    iApply (run_chain runtime make (finish_binding cls a) (cls,a)
      (create n cls a) (finish_creation model cls a) w
      (λ out _, hold cls ∗ frame a ∗ refs out)%I with "(Hnew [//] Hcls Ha Hw) []").
    - by iIntros (e mid _) "$".
    - iIntros (obj mid _) "(Hcls & Ha & Ho) Hw".
      by iApply (run_finish with "Hselect Hinit Hdrop Hcls Ha Ho Hw").
  Qed.

  Definition creation_branches (inspect : O -> entry) (fail : creation_error -> entry)
      (make : N -> entry) (route : creation_route O N) :=
    match route with
    | InspectArgument x => inspect x
    | CreationFailure fault => fail fault
    | Construct n => construct_binding (make n)
    end.

  Lemma implement_type_call read inspect fail make :
    item_choice_spec runtime hold frame choice read -∗
    (□ ∀ x, selected (step (InspectArgument x)) (InspectArgument x) (inspect x)) -∗
    (□ ∀ fault, selected (step (CreationFailure fault)) (CreationFailure fault) (fail fault)) -∗
    (□ ∀ n, selected (create n) (Construct n) (make n)) -∗
    choose_spec -∗ init_spec -∗ drop_spec -∗
    item_call_spec runtime hold frame hold (type_call model)
      (item_selection read (creation_branches inspect fail make)).
  Proof.
    iIntros "#Hread #Hinspect #Hfail #Hmake #Hselect #Hinit #Hdrop".
    iApply (implement_selection runtime hold frame hold choice step with "Hread []").
    iIntros "!>" ([x|fault|n]).
    - by iApply "Hinspect".
    - by iApply "Hfail".
    - by iApply (implement_construct n (make n) with "(Hmake) Hselect Hinit Hdrop").
  Qed.
End Creation.
