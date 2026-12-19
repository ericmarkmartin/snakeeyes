From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextEdge CacheProgram ContextActions.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Argument Loan
  SequenceCalls Realization RealizeCalls RealizeHint RealizePublication
  RegisteredContext ContextRelease.

Section Actions.
  Context `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (frame Id * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Local Notation src := (owner site).
  Local Notation state := (storage γ η site current).
  Local Notation held := (accepted_ref (root γ)).
  Local Notation read := (getter γ η site current).
  Local Notation install := (swap γ η site current write).

  Definition quiet := action γ η site current Some release.
  Definition discard := optional_binding quiet identity_binding.
  Definition note := action γ η site current (λ _,None)
    (λ p : Id * option Id,observe p.1 p.2).
  Definition clear := loan_binding install discard.

  Lemma run_quiet x w rs err :
    root γ x -∗ state w (register rs (Some x)) err -∗
    run quiet x (λ _,state (release x err w) rs err).
  Proof. exact (run_action γ η site current Some release x w rs err eq_refl). Qed.

  Lemma run_discard v w rs err :
    held v -∗ state w (register rs v) err -∗
    run discard v (λ _,state (dispose v err w) rs err).
  Proof. destruct v; first apply run_quiet. by iIntros "_ $". Qed.

  Lemma run_note x v w rs err :
    state w rs err -∗ run note (x,v) (λ _,state (observe x v err w) rs err).
  Proof.
    iIntros "Hw". by iApply (run_action γ η site current (λ _,None)
      (λ p : Id * option Id,observe p.1 p.2) (x,v) w rs err with "[] Hw").
  Qed.

  Lemma run_clear w rs err :
    state w rs err -∗ run clear (src,None)
      (λ _,state (dispose (current w) err (write w None)) rs err).
  Proof.
    iIntros "Hw".
    iPoseProof (run_swap γ η site current write w rs err None eq_refl
      with "Hw []") as "H"; first done.
    iApply (run_wand install with "H"). iIntros (v) "(-> & Hx & Hw)".
    by iApply (run_discard with "Hx Hw").
  Qed.

  (* The setter and the getter release independent references to the
     same replacement. The getter loan survives until the clear returns. *)
  Definition clear_and_release :=
    sequence_calls clear discard (λ _ : option Id,(src,None)) (λ v _,v).
  Definition observed := sequence_calls note clear_and_release id (λ p _,p.2).
  Definition body := sequence_calls read observed (λ _ : Id,src) pair.
  Definition saved := protected γ η site current body.
  Definition finalize := sequence_calls saved quiet id (λ x _,x).

  Lemma run_body x w rs :
    state w rs None -∗ run body x (λ _,state (callback x w) rs None).
  Proof.
    iIntros "Hw".
    iPoseProof (run_getter γ η site current w rs None with "Hw") as "H".
    iApply (run_wand read with "H"). iIntros (v) "(-> & Hx & Hw)".
    iPoseProof (run_note x (current w) _ _ _ with "Hw") as "H".
    iApply (run_wand note with "H"). iIntros (_) "Hw".
    iPoseProof (run_clear with "Hw") as "H".
    iApply (run_wand clear with "H"). iIntros (_) "Hw".
    by iApply (run_discard with "Hx Hw").
  Qed.

  Theorem run_finalize x w rs err :
    root γ x -∗ state w (register rs (Some x)) err -∗
    run finalize x (λ _,state (nested x err w) rs err).
  Proof.
    iIntros "Hx Hw".
    iPoseProof (run_protected γ η site current body x w _ err (callback x w)
      (register rs (Some x)) with "Hw []") as "H".
    { iIntros "Hw". by iApply (run_body with "Hw"). }
    iApply (run_wand saved with "H"). iIntros (_) "Hw".
    by iApply (run_quiet with "Hx Hw").
  Qed.

  Lemma realize_quiet : realizable quiet.
  Proof. apply realize_action. Qed.

  Lemma realize_discard : realizable discard.
  Proof. apply realize_optional_binding; [apply realize_quiet|apply realize_identity]. Qed.

  Lemma realize_body : realizable body.
  Proof.
    apply realize_calls; first apply realize_getter.
    apply realize_calls; first apply realize_action.
    apply realize_calls; last apply realize_discard.
    apply realize_loan; [apply realize_swap|apply realize_discard].
  Qed.

  Theorem realize_finalize : realizable finalize.
  Proof.
    apply realize_calls; last apply realize_quiet. by apply realize_protected, realize_body.
  Qed.
End Actions.
