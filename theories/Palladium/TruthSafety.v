From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size RootList SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Safety Sequences Length Initialization
  Analysis Infer AbstractCalls Decision DecisionTyping DecisionSafety TruthSequence TruthPredict TruthType.

Section Start.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable methods : gmap Id length_slot.
  Variable d : nat.

  (* [d] additional aliases share a single payload permission. The
     initial table can contain arbitrary overrides or no slot at all. *)
  Definition alias_start := SequenceState (storage (sequence_start h x hd family items)) methods.
  Definition receiver_locals := replicate d x ++ [x].
  Local Notation phase := (Published family items).

  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.

  Lemma alias_names γ η info :
    names (alias_context (Σ := Σ) γ η x hd d family items info) = receiver_locals.
  Proof. rewrite /receiver_locals. induction d as [|n IH]; first done. simpl. by rewrite IH. Qed.

  Lemma bootstrap_aliases fault info :
    heap_closed h -> object_at h x (sequence_record hd phase) -> live h fault ->
    slot_evidence alias_start (sequence_class hd) (known_slot info) ->
    ⊢ |==> ∃ γ η,
      list_roots γ receiver_locals ∗
      graph_runtime objects γ id (sequence_extra fault γ η) alias_start None ∗
      evidence (alias_context γ η x hd d family items info) alias_start.
  Proof.
    intros Hclosed Hx Hfault Hslot.
    iMod (bootstrap_sequence fault h x hd family items Σ Hclosed Hx Hfault)
      as (γ η) "(Hroots & Hw & Henv)".
    iEval (rewrite /evidence /initial big_sepL_singleton) in "Henv".
    iDestruct "Henv" as "[Hpub _]".
    iDestruct "Hw" as "(Hg & %Hok & Ha & Hfault)". iDestruct "Hg" as (rs) "[Hs _]".
    have Hlive : Forall (live h) (replicate d x).
    { apply Forall_forall. intros y Hy. apply elem_of_replicate in Hy as [-> _]. by eexists. }
    iMod (acquire_list_roots γ h rs _ Hlive with "Hs") as "[Hs Hcopies]".
    iModIntro. iExists γ, η. rewrite /receiver_locals list_roots_app alias_permission.
    iFrame "Hcopies Hroots Hpub Ha Hfault". iSplit; last done.
    iSplitL; last done. iExists _. by iFrame.
  Qed.
End Start.

Definition alias_resources (Id : Type) `{Countable Id} : gFunctors :=
  #[invΣ; sequencesΣ Id; ghost_varΣ (machine_state (sequence_state Id) Id)].
Arguments alias_resources Id {_ _}.

(* Reuse the same initialization and final graph check for any query
   and leaf language over this graph, including effectful size methods. *)
Section AliasSafety.
  Context {Slot Label F : Type} `{Countable Id}.
  Variable model : runtime_model (sequence_state Id) Id Slot F.
  Variable ask : Label -> runtime_action (sequence_state Id) Id bool.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable methods : gmap Id length_slot.
  Variable d : nat.
  Local Notation start := (alias_start h x hd family items methods).
  Local Notation resources := (alias_resources Id).

  Theorem alias_decision_safe info zs tree r (φ : outcome Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record hd (Published family items)) ->
    live h fault -> slot_evidence start (sequence_class hd) (known_slot info) ->
    (∀ γ η δ, decision_typed (Σ := resources) model ask γ δ objects (sequence_extra fault γ η)
      (alias_context γ η x hd d family items info) zs tree (observed (admits fault r))) ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := decision_machine model ask) NotStuck
      (enter (receiver_locals x d) zs tree) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Hclosed Hx Hreserved Hslot Htyped Hpost.
    apply (decision_typed_adequacy model ask objects resources).
    iIntros (δ). iMod (bootstrap_aliases h x hd family items methods d resources fault info
      Hclosed Hx Hreserved Hslot) as (γ η) "(Hroots & Hw & Henv)".
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (alias_context γ η x hd d family items info), (observed (admits fault r)).
    iFrame "Hroots Hw Henv". iSplit; first by iPureIntro; apply alias_names. iSplit.
    - iPureIntro. apply Htyped.
    - iIntros (after out) "Hw %Hout".
      iDestruct (graph_exit objects resources γ (sequence_extra fault γ η) after out with "Hw")
        as %Hvalid. iPureIntro. split; [by apply Hpost|done].
  Qed.
End AliasSafety.

Section Checked.
  Context `{Countable Id}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable table : gmap Id boolean_method.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable methods : gmap Id length_slot.
  Variable d : nat.
  Local Notation model := (sequence_model limit fault).
  Local Notation ask := (question limit fault table).
  Local Notation start := (alias_start h x hd family items methods).
  Local Notation effective := (table !! sequence_class hd).

  Theorem truth_safe info rs zs tree r (φ : outcome Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record hd (Published family items)) ->
    live h fault -> slot_evidence start (sequence_class hd) (known_slot info) ->
    predicts_count items (stored_count info) -> registers rs zs ->
    check_truth mode limit family effective d rs tree info = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := decision_machine model ask) NotStuck
      (enter (receiver_locals x d) zs tree) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Hclosed Hx Hreserved Hslot Hcount Hregs Hcheck Hpost.
    eapply alias_decision_safe; [done|exact Hx|done|exact Hslot| |exact Hpost].
    intros γ η δ. exact (truth_typed mode limit fault table γ η δ x hd family d
      items info rs zs tree r Hcount Hregs Hcheck).
  Qed.
End Checked.
