From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size.
From SnakeEyes.Palladium Require Import Language Resources Sequences Length Analysis
  AbstractCalls FrameFacts ReturnObject ReturnSafety Decision DecisionObserve DecisionObject
  TruthSequence TruthSafety Select SelectReport SelectChecks.

Section Execution.
  Context {W Slot Label F : Type} `{Countable Id}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable heap : W -> object_heap Id.
  Local Notation lang := (decision_machine (return_model m) (result_query ask)).

  (* Recover the complete effect of the tested operand, even when
     the inferred report kept only a possible exception. *)
  Theorem observe_short_circuit x y how test w P :
    adequate (Λ := lang) NotStuck (enter [y;x] [] (short_circuit how test))
      ((w,None),None) (object_exit heap P) ->
    adequate (Λ := lang) NotStuck (enter [y;x] [] (short_circuit how test))
      ((w,None),None) (object_exit heap (λ after out, P after out ∧
        ∃ r, ask test x w r after ∧ out = operand_result how x y r)).
  Proof.
    intros Hsafe. eapply decision_observation; first exact Hsafe.
    intros k status [[after channel] pending] Hrun
      (out & Hdecode & Hp & Hclosed & Hlive & Hpost).
    exists out. split; first done. split; first done. split; first done.
    split; first done. split; first done.
    apply decode_object_exact in Hdecode as [Hch ->]. simpl in Hch, Hp. subst channel pending.
    apply (short_circuit_exact m ask how test x y w k out after)
      in Hrun as (r & Ha & _ & ->). by exists r.
  Qed.
End Execution.

Section Resources.
  Context `{Countable Id}.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x y : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable methods : gmap Id length_slot.
  Local Notation world := (sequence_state Id).
  Local Notation start := (alias_start h x hd family items methods).
  Local Notation phase := (Published family items).
  Local Notation context γ η info :=
    (receiver_env [y] (alias_context γ η x hd 0 family items info)).
  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.

  (* Acquire [y] separately even if the two input identities are equal
     or [y] is also held by [x]'s payload. *)
  Lemma bootstrap_operands info :
    heap_closed h -> object_at h x (sequence_record hd phase) -> live h fault -> live h y ->
    slot_evidence start (sequence_class hd) (known_slot info) ->
    ⊢ |==> ∃ γ η, list_roots γ [y;x] ∗ evidence (context γ η info) start ∗
      graph_runtime objects γ id (sequence_extra fault γ η) start None.
  Proof.
    intros Hclosed Hx Hfault Hy Hslot.
    iMod (bootstrap_aliases h x hd family items methods 0 Σ fault info
      Hclosed Hx Hfault Hslot) as (γ η) "(Hroots & [Hg Hextra] & Henv)".
    iDestruct "Hg" as (rs) "[Hs Hpending]".
    iMod (root_acquire γ h rs y Hy with "Hs") as "[Hs Hy]".
    iModIntro. iExists γ, η. rewrite receiver_evidence /list_roots big_sepL_cons.
    iFrame "Hy Hroots Hextra Henv". iExists _. by iFrame.
  Qed.

  Context `{!invGpreS Σ, !ghost_varG Σ (machine_state world Id),
    !ghost_varG Σ (machine_state (result_world world Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable tests : gmap Id boolean_method.
  Local Notation model := (sequence_model limit fault).
  Local Notation ask := (question limit fault tests).
  Local Notation lang := (decision_machine (return_model model) (result_query ask)).

  Theorem inferred_selection_safe how info r :
    heap_closed h -> object_at h x (sequence_record hd phase) -> live h fault -> live h y ->
    slot_evidence start (sequence_class hd) (known_slot info) ->
    predicts_count items (stored_count info) ->
    infer_selection mode limit family (tests !! sequence_class hd) how x y info = Some r ->
    adequate (Λ := lang) NotStuck (enter [y;x] [] (short_circuit how tt))
      ((start,None),None) (object_exit objects (λ after out,
        selection_result fault x hd family r after out ∧
        ∃ result, ask tt x start result after ∧ out = operand_result how x y result)).
  Proof.
    intros Hclosed Hx Hfault Hy Hslot Hcount Hinfer.
    apply observe_short_circuit. apply (object_decision_adequacy model ask objects Σ); first done.
    iIntros (δ).
    iMod (bootstrap_operands info Hclosed Hx Hfault Hy Hslot)
      as (γ η) "(Hroots & Henv & Hw)".
    iModIntro. iExists γ, (sequence_extra fault γ η), (context γ η info),
      (selection_post fault x hd family γ η r). iFrame "Hroots Henv Hw". iSplit; first done.
    iSplit.
    - iPureIntro. exact (infer_selection_typed mode limit fault tests γ η δ x y hd family
        how items info r [] Hcount Hinfer).
    - iIntros (after out) "Hw _ HQ". by iApply (selection_observe with "Hw HQ").
  Qed.
End Resources.
