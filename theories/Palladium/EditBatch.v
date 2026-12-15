From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer AbstractCalls Identity IdentityFacts PairAnalysis PairFacts FrameFacts
  FrameAnalysis ObjectAnalysis Items ActionUpdate PairOperations ListEdits EditStorage Unreachable
  PairEdits PairBootstrap InferAdequacy Initialization Safety.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Iris Require Import RootList.

(* The compiler emits ordinary calls. A failed indexed replacement
   propagates the error and skips the rest of the batch. The functional
   evaluator predicts both exit and ordered rows, including mutations
   already completed before a failure. *)
Definition edits := list (side * list_edit side).
Definition level (s : side) := match s with First => 0 | Second => 1 end.
Fixpoint edit_program (ops : edits) : code paired_call :=
  match ops with
  | [] => ReturnConstant 0
  | (s,op)::rest => Call (EditList op) (level s) (edit_program rest)
  end.

Lemma edit_scope ops : check_scope 2 0 (edit_program ops) = true.
Proof. induction ops as [|[[] op] rest IH]; done. Qed.

Section Batch.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable receivers : duo Id.
  Variable headers : duo (sequence_header Id).
  Local Notation kinds := (ListPayload,ListPayload).
  Local Notation profile := (profile_of headers kinds).
  Local Notation model := (paired_model limit fault receivers).
  Local Notation rec s := (pick receivers s).
  Local Notation hdr s := (pick headers s).
  Local Notation plan := (outcome Id * duo (list Id))%type.
  Implicit Types (rows : duo (list Id)) (s : side) (op : list_edit side)
    (w : sequence_state Id) (ops : edits) (result : plan).

  Fixpoint run_edits ops rows : plan :=
    match ops with
    | [] => (Returned 0%Z,rows)
    | (s,op)::rest =>
        match edit_items (pick receivers) op (pick rows s) with
        | Some updated => run_edits rest (change_one s updated rows)
        | None => (Raised fault,rows)
        end
    end.

  Definition exact_rows rows w :=
    ∀ s, payloads (storage w) !! rec s = Some (hdr s, Published ListPayload (pick rows s)) ∧
      object_at (objects w) (rec s) (sequence_record (hdr s) (Published ListPayload (pick rows s))) ∧
      effective_slot w (rec s) = Some StoredLength.

  Lemma edit_sizes rows s op xs :
    edit_items (pick receivers) op (pick rows s) = Some xs ->
    edit_effect TrackUpdates op s (starting_pair rows) =
      starting_pair (change_one s xs rows).
  Proof.
    intros Hhit. have Hlen := edit_length _ _ _ _ Hhit.
    destruct s; rewrite /edit_effect /change_one /starting_pair /starting_facts /=;
      by rewrite Hlen.
  Qed.

  Section Typing.
    Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
      !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
    Variable γ : object_names.
    Variable η δ : gname.
    Local Notation aux := (sequence_extra fault γ η).
    Local Notation env rows := (pair_env γ η receivers headers profile [] rows (starting_pair rows)).

    Definition batch_post result : postcondition Σ (sequence_state Id) Id :=
      λ w out, (⌜out = result.1⌝ ∗ evidence (env result.2) w)%I.

    Theorem edit_typed ops rows :
      typed model γ δ objects aux (env rows) (edit_program ops)
        (batch_post (run_edits ops rows)).
    Proof.
      induction ops as [|[s op] rest IH] in rows |- *.
      - apply TyConstant. iIntros (w) "Henv". by iFrame.
      - simpl. have Hi : names (env rows) !! level s = Some (rec s) by destruct s.
        have Hkind : pick (families profile) s = ListPayload by destruct s.
        destruct (edit_items (pick receivers) op (pick rows s)) as [xs|] eqn:Hedit.
        + eapply TyCall with (x := rec s) (Δ := env (change_one s xs rows)); [done|done| |by apply IH].
          rewrite -(edit_sizes _ _ _ _ Hedit). by apply pair_edit_success.
        + eapply TyCall with (x := rec s) (Δ := unreachable (env rows));
            [done|apply same_unreachable_names| |].
          * apply edit_rejected; [done|done|]. iIntros (w) "Henv". by iFrame.
          * eapply type_unreachable; [done|exact Hi|apply edit_scope].
    Qed.

    Lemma edit_rows rows w err :
      graph_runtime objects γ id aux w err -∗ evidence (env rows) w -∗ ⌜exact_rows rows w⌝.
    Proof.
      rewrite state_store. iIntros "Hs Henv". iIntros (s).
      iDestruct "Hs" as (rs) "[Hs _]".
      iEval (rewrite (pair_evidence _ _ _ _ _ _ _ _ _ s)) in "Henv".
      iDestruct "Henv" as "[[Hpub %Hslot] _]".
      iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
      iDestruct "Hs" as "[%Hok _]". iPureIntro.
      have Hrecord := Hok _ _ _ Hrow.
      have Hkind : pick (families profile) s = ListPayload by destruct s.
      rewrite Hkind in Hrow, Hrecord. split; first done. split; first done.
      rewrite /effective_slot /objects Hrecord. by destruct s.
    Qed.
  End Typing.

  Local Definition resources : gFunctors :=
    #[invΣ; sequencesΣ Id; ghost_varΣ (machine_state (sequence_state Id) Id)].

  Theorem edit_program_safe ops rows (h : object_heap Id) result :
    separate receivers -> heap_closed h ->
    object_at h receivers.1 (sequence_record headers.1 (Published ListPayload rows.1)) ->
    object_at h receivers.2 (sequence_record headers.2 (Published ListPayload rows.2)) ->
    live h fault -> run_edits ops rows = result ->
    adequate (Λ := palladium model) NotStuck
      (Running [receivers.1;receivers.2] (edit_program ops))
      (pair_start h receivers headers kinds rows,None)
      (λ out σ, out = result.1 ∧ exit_valid objects out σ ∧ exact_rows result.2 σ.1).
  Proof.
    intros Hsep Hclosed Hfirst Hsecond Hlive <-.
    apply (typed_state_adequacy model objects resources).
    iIntros (δ). iMod (bootstrap_pair h receivers headers kinds rows resources fault
      Hsep Hclosed Hfirst Hsecond Hlive) as (γ η) "(Hroots & Hw & Henv)".
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (pair_env γ η receivers headers profile [] rows (starting_pair rows)),
      (batch_post γ η (run_edits ops rows)).
    iFrame "Hroots Hw Henv". iSplit; first done. iSplit.
    - iPureIntro. apply edit_typed.
    - iIntros (after out) "Hr [%Hout Henv]".
      iDestruct (graph_exit objects resources γ (sequence_extra fault γ η) after out
        with "Hr") as %Hvalid.
      iDestruct (edit_rows γ η _ _ _ with "Hr Henv") as %Hrows.
      done.
  Qed.
End Batch.
