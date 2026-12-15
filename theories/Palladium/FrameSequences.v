From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Initialization ReturnObject ReturnTyping ReturnCalls ReturnSequences FrameLink FrameTyping
  FrameSafety Handling.
From iris.program_logic Require Import adequacy.

Section Bootstrap.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Local Notation model := (sequence_model limit fault).
  Local Notation start := (sequence_start h x header family items).
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ bool, !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.

  Theorem linked_sequence_returns {Slot F} (active : runtime_model (sequence_state Id) Id Slot F)
      body next
      (Q : object_names -> gname -> postcondition Σ (sequence_state Id) Id)
      (φ : outcome Id -> machine_state (sequence_state Id) Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record header (Published family items)) ->
    live h fault ->
    (∀ γ η δ ε, linked_typed active γ δ ε objects (sequence_extra fault γ η)
      (initial γ η x header family items (Some StoredLength)) body next (Q γ η)) ->
    (∀ γ η after out,
      graph_runtime objects γ id (sequence_extra fault γ η) after (pending_error out) -∗
      Q γ η after out -∗ ⌜φ out (after,pending_error out)⌝) ->
    adequate (Λ := linked_machine active) NotStuck
      (Callee (Running [x] body) next) (inl ((start,None),None)) (caller_exit objects φ).
  Proof.
    intros Hclosed Hx Hfault Htyped Hpost. apply (linked_state_adequacy active objects Σ).
    iIntros (δ ε). iMod (bootstrap_sequence fault h x header family items Σ Hclosed Hx Hfault)
      as (γ η) "(Hroots & Hw & Henv)".
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (initial γ η x header family items (Some StoredLength)), (Q γ η).
    iFrame "Hroots Hw Henv". iSplit; first done. iSplit; first by iPureIntro; apply Htyped.
    iIntros (after out) "Hr HQ". by iApply (Hpost γ η after out with "Hr HQ").
  Qed.

  Theorem linked_sequence_adequacy body next
      (Q : object_names -> gname -> postcondition Σ (sequence_state Id) Id)
      (φ : outcome Id -> machine_state (sequence_state Id) Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record header (Published family items)) ->
    live h fault ->
    (∀ γ η δ ε, linked_typed model γ δ ε objects (sequence_extra fault γ η)
      (initial γ η x header family items (Some StoredLength)) body next (Q γ η)) ->
    (∀ γ η after out,
      graph_runtime objects γ id (sequence_extra fault γ η) after (pending_error out) -∗
      Q γ η after out -∗ ⌜φ out (after,pending_error out)⌝) ->
    adequate (Λ := linked_machine model) NotStuck
      (Callee (Running [x] body) next) (inl ((start,None),None)) (caller_exit objects φ).
  Proof. apply (linked_sequence_returns model). Qed.
End Bootstrap.

Section Rules.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ ε : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation caller := (typed model γ ε objects aux).
  Local Notation linked := (linked_typed model γ δ ε objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Implicit Types (Γ : env) (Q : postcondition Σ (sequence_state Id) Id) (x : Id).

  (* Only a successful lookup has to supply a frame for next. In
     particular, an out-of-range index need not type-check next. *)
  Lemma take_then x header items k n next Q :
    (∀ y, at_index items n = Some y -> ∃ Δ : env, names Δ = [y] ∧ caller Δ next Q ∧
      ∀ w, sequence_type γ η header ListPayload [] k w x -∗ evidence Δ w) ->
    (at_index items n = None -> ∀ w, sequence_type γ η header ListPayload items k w x -∗
      Q w (Raised fault)) ->
    linked (initial γ η x header ListPayload items k) (take_item n) next Q.
  Proof.
    intros Hhit Hmiss. split; first done.
    exists (taken fault x header items n Σ k γ η). split.
    { exact (take_typed limit fault x header items n Σ k γ η δ). }
    split.
    - iIntros (w y) "Hw [%Hout Hrow]". rewrite /item_result in Hout.
      destruct (at_index items n) as [z|] eqn:Hi; last done. injection Hout as <-.
      destruct (Hhit y eq_refl) as (Δ & Hnames & Htyped & Henv).
      iExists Δ. iFrame "Hw". iSplit; first done. iSplit; first done. by iApply Henv.
    - iIntros (w e) "[%Hout Hrow]". rewrite /item_result in Hout.
      destruct (at_index items n) as [z|] eqn:Hi; first done. injection Hout as ->.
      by iApply Hmiss.
  Qed.

  Lemma try_return Γ zs f i x yes no P normal failed :
    unchanged_hook fault f normal failed ->
    names Γ !! i = Some x ->
    (normal -> object_typed model γ δ objects aux Γ zs yes P) ->
    (failed -> object_typed model γ δ objects aux ((fault,unknown)::Γ) zs no P) ->
    object_typed model γ δ objects aux Γ zs (TryCall (Invoke f) i yes no) P.
  Proof.
    intros Hhook Hi Hyes Hno.
    eapply return_try with (x := x) (Δ := Γ) (D := λ e, (e,unknown)::Γ)
      (N := normal) (P := λ e, e = fault ∧ failed); [done|done|done| |done|exact Hyes|].
    - intros token. by apply unchanged_operation.
    - by intros e [-> Hfailed]; apply Hno.
  Qed.
End Rules.
