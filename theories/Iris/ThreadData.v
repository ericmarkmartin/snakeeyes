From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI ThreadData.
Require SnakeEyes.Runtime.FrameScopes.
From SnakeEyes.Iris Require Import Contract ThreadAPI Reference.

Section Data.
  Context {Σ : gFunctors} {W I A O E P V : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option P -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> P.
  Variable owned : P -> O -> iProp Σ.
  Variable dicts : state_dicts W T I O E.
  Variable frames : T -> FrameScopes.scopes W A O E.
  Implicit Types (slot : state_slot T I) (t current : T) (i : I) (w : W) (v : V).

  Definition dict_post t i slot w v : iProp Σ :=
    (∃ out after, ⌜get_dict dicts slot w out after⌝ ∗ ⌜attached_thread model worker t i after⌝ ∗
      ⌜current_borrow denotes live address after out v⌝ ∗ runtime after None)%I.

  Definition dict_spec {K : Type} (key : T -> I -> state_slot T I)
      (select : T -> I -> K) (entry : binding Σ K V) : iProp Σ :=
    (□ ∀ t i w, ⌜attached_thread model worker t i w⌝ -∗ runtime w None -∗
      run entry (select t i) (dict_post t i (key t i) w))%I.

  (* The implementation checks the current state before it tries to
     allocate a dictionary. An unattached caller obtains a null result. *)
  Definition thread_dict_spec (entry : binding Σ unit V) : iProp Σ :=
    (dict_spec (λ t _, ThreadSlot t) (λ _ _, tt) entry ∗
      □ ∀ w, ⌜worker_has model worker None w⌝ -∗ runtime w None -∗
      run entry tt (λ v, ⌜denotes v None⌝ ∗ runtime w None))%I.

  Definition interpreter_dict_spec (entry : binding Σ I V) : iProp Σ :=
    dict_spec (λ _ i, InterpreterSlot i) (λ _ i, i) entry.

  Lemma existing_dict {K : Type} key (select : T -> I -> K) entry t i w obj :
    attached_thread model worker t i w -> stored dicts w (key t i) = Some obj ->
    dict_spec key select entry -∗ runtime w None -∗
    run entry (select t i) (λ v, ⌜current_borrow denotes live address w (Some obj) v⌝ ∗
      runtime w None)%I.
  Proof.
    iIntros (Hattached Hstored) "#Hget Hw".
    iApply (run_wand with "(Hget [//] Hw)"). iIntros (v) "H".
    iDestruct "H" as (out after Hread) "(_ & %Hv & Hw)".
    destruct (get_existing _ _ _ _ _ _ Hstored Hread) as [-> ->]. by iFrame.
  Qed.

  (* The same materialization as PyEval_GetFrame. A non-null result of
     PyThreadState_GetFrame transfers a strong reference to its caller. *)
  Definition frame_post current t i w v : iProp Σ :=
    (∃ out after, ⌜FrameScopes.get_frame (frames t) w out after⌝ ∗
      ⌜attached_thread model worker current i after⌝ ∗
      optional_owned denotes owned out v ∗ runtime after None)%I.

  Definition thread_frame_spec (entry : binding Σ T V) : iProp Σ :=
    (□ ∀ current t i w, ⌜attached_thread model worker current i w⌝ -∗
      ⌜usable_thread model worker t i w⌝ -∗ runtime w None -∗
      run entry t (frame_post current t i w))%I.

  Lemma visible_frame current t i w a f v :
    FrameScopes.current (frames t) w = Some a -> FrameScopes.visible (frames t) w a = Some f ->
    frame_post current t i w v -∗ optional_owned denotes owned (Some f) v ∗ runtime w None.
  Proof.
    iIntros (Ha Hf) "H". iDestruct "H" as (out after Hread) "(_ & Hframe & Hw)".
    destruct (FrameScopes.already_visible _ _ _ _ _ _ Ha Hf Hread) as [-> ->]. by iFrame.
  Qed.

  Lemma read_current_frame (thread_value : option T -> V -> Prop) query read t i w :
    attached_thread model worker t i w ->
    current_spec model worker (λ w, runtime w None) (λ t _, thread_value (Some t)) query -∗
    thread_frame_spec read -∗ runtime w None -∗
    run query tt (λ p, ⌜thread_value (Some t) p⌝ ∗ run read t (frame_post t t i w))%I.
  Proof.
    iIntros (Hcurrent) "#Hget #Hread Hw". have Husable := proj1 Hcurrent.
    iApply (run_wand with "(Hget [//] Hw)"). iIntros (p) "[$ Hw]".
    iApply ("Hread" $! t t i w with "[//] [//] Hw").
  Qed.
End Data.
