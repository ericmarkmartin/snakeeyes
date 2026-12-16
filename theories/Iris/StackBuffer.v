From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects GraphEdit StackCall StackScene.
From SnakeEyes.Iris Require Import Contract Methods Ownership Realization BindingScope
  GraphEdit GraphTransition StackReserve StackState AreaLedger.

Lemma obtain_checked n w :
  let r := obtain n w in
  pool r.2 = pool w ∧ available (pool r.2) (pending r.1) ∧
    areas r.2 = match r.1 with
                | Returned _ => areas w ⊎ {[+ n +]}
                | Raised _ => areas w
                end.
Proof.
  unfold obtain. destruct (mode w); try done.
  split; first done. split; [apply exhausted_live|done].
Qed.

Section Buffers.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Existing Instance objects_rootsG.
  Variable γ : object_names.
  Variable η χ : gname.
  Local Notation runtime := (StackState.state γ η χ).
  Local Notation skip := (λ _ : nat, @None nat).

  Definition take_area n w (_ : option nat) :=
    let r := obtain n w in (r.1,r.2,pending r.1).
  Definition return_to_pool n w err := (tt,give_back n err w,err).

  Definition allocator : buffers Σ nat :=
    Buffers (scoped (edit_step γ pool η take_area skip (λ _, None)))
      (scoped (edit_step γ pool η return_to_pool skip (λ _, None))).

  Theorem acquire_area :
    ⊢ acquire_spec memory runtime (lease χ) allocator.
  Proof.
    iIntros "!>" (n w _) "Hw". iEval (rewrite split_state) in "Hw".
    iDestruct "Hw" as "[Hs Hl]".
    destruct (obtain_checked n w) as (Hpool & Herr & Hareas).
    iModIntro. iApply (run_edit γ pool η take_area skip (λ _, None) n w None _
      with "Hs []").
    - rewrite /take_area /= Hpool. constructor.
    - done.
    - done.
    - done.
    - iIntros "Hs _". iExists (obtain n w).2. rewrite split_state. iFrame "Hs". iApply bupd_sep; iSplitR; first done.
      rewrite Hareas. unfold take_area. cbn [fst snd].
      destruct (obtain n w).1 as [[]|e]; last by iFrame.
      iMod (issue χ (areas w) n with "Hl") as "[Hl Hn]". by iFrame.
  Qed.

  Theorem release_area :
    ⊢ free_spec memory runtime (lease χ) allocator.
  Proof.
    iIntros "!>" (n err w) "Hn Hw". iEval (rewrite split_state) in "Hw".
    iDestruct "Hw" as "[Hs Hl]".
    iDestruct (lease_present with "Hl Hn") as %Hpresent.
    iMod (surrender with "Hl Hn") as "Hl".
    iModIntro. iApply (run_preserving γ pool η return_to_pool skip (λ _, None)
      n w err _ with "Hs []").
    - apply SameGraph.
    - done.
    - done.
    - done.
    - iIntros "Hs _". iModIntro. iExists (give_back n err w). iSplit; first done.
      rewrite split_state. by iFrame.
  Qed.

  Lemma realize_acquire : realizable (acquire allocator).
  Proof. apply realize_scoped, realize_edit. Qed.
  Lemma realize_free : realizable (return_area allocator).
  Proof. apply realize_scoped, realize_edit. Qed.
End Buffers.
