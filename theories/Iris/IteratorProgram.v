From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Indexed LengthHint
  EffectProgram HintProgram SequenceIterator IteratorProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion RootedOperation
  Ownership GraphTransition PoolCall ProgramCall Realization LengthHint HintProgram
  WithIterator SequenceIterator.

Section Program.
  Context `{Countable Id, !objectsG Σ Id} {W M : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation runtime := (state (W:=W) γ pool η).
  Local Notation hold := (root γ).
  Context {maximum : Z}.
  Variable p : iterator_program W Id M Id maximum.
  Local Notation len := (length_value maximum).
  Local Notation m := (IteratorProgram.model p).
  Local Notation refs := (success_refs hold).
  Local Notation issue fn := (PoolCall.invoke γ pool η fn Some).
  Local Notation open_it := (issue (open_source p)).
  Local Notation snapshot := (ProgramCall.read γ pool η (λ it w, capture_next p w it)).
  Local Notation release := (ProgramCall.release γ pool η (drop (guess p))).
  Local Notation blank := (issue (λ _ : unit, reserve p)).
  Local Notation extend_it dst :=
    (λ arg : Id * M * len, extend_list p dst arg.1.1 arg.1.2 arg.2).
  Local Notation finish :=
    (λ arg : Id * unit * len, make_tuple p arg.1.1 arg.2).
  Local Notation build := (issue finish).

  Definition predict kind := estimator γ pool η (guess p) (defaults p kind).
  Definition push dst := PoolCall.invoke γ pool η (extend_it dst) (λ _, None).
  Definition entry := SequenceIterator.entry open_it snapshot predict blank push build release.

  Lemma realize kind : realizable (entry kind).
  Proof.
    refine (SequenceIterator.realize_entry open_it snapshot predict blank push build release
      _ _ _ _ _ _ _ kind).
    - apply realize_invoke.
    - apply ProgramCall.realize_read.
    - intros k. exact (realize_estimator γ pool η (guess p) (defaults p k)).
    - apply realize_invoke.
    - intros dst. apply realize_invoke.
    - apply realize_invoke.
    - apply ProgramCall.realize_release.
  Qed.

  Hypothesis Hlive : ∀ x, live pool x.

  Lemma open_ok : ⊢ rooted_operation runtime hold (get_stream m) open_it.
  Proof.
    iIntros "!>" (src w) "Hx Hw". iApply (run_effect_frame with "Hx").
    iApply (run_program γ pool η Hlive (open_source p) Some src w with "Hw").
  Qed.

  Lemma snapshot_ok : ⊢ capture_spec runtime hold (next_slot m) snapshot.
  Proof.
    iIntros "!>" (it w) "Hit Hw".
    iApply (ProgramCall.run_read γ pool η Hlive _ it w None _ with "Hw"). iIntros "Hw". by iFrame.
  Qed.

  Lemma reserve_ok : ⊢ reserve_spec m runtime hold blank.
  Proof.
    iIntros "!>" (w) "Hw".
    iApply (run_program γ pool η Hlive (λ _ : unit, reserve p) Some tt w with "Hw").
  Qed.

  Lemma push_ok : ⊢ push_spec m runtime hold push.
  Proof.
    iIntros "!>" (dst) "!>". iIntros (it token n w _) "Hdst Hit Hw".
    iApply (run_effect_frame with "Hdst"). iApply (run_effect_frame with "Hit").
    iApply (run_program γ pool η Hlive (extend_it dst) (λ _, None) (it,token,n) w with "Hw").
  Qed.

  Lemma build_ok : ⊢ tuple_spec m runtime hold build.
  Proof.
    iIntros "!>" (it token n w _) "_ Hit Hw".
    iApply (run_effect_frame with "[]"); first done. iApply (run_effect_frame with "Hit").
    iApply (run_program γ pool η Hlive finish Some (it,token,n) w with "Hw").
  Qed.

  Lemma implementation :
    ⊢ □ ∀ kind, rooted_operation runtime hold (collect_iterator m kind) (entry kind).
  Proof.
    iApply (SequenceIterator.implementation m runtime hold open_it snapshot predict blank
      push build release with "[] [] [] [] [] [] []").
    - iApply open_ok.
    - iApply snapshot_ok.
    - iIntros "!>" (kind). iApply (estimator_ok γ pool η (guess p) (defaults p kind) Hlive).
    - iApply reserve_ok.
    - iApply push_ok.
    - iApply build_ok.
    - iApply (release_ok γ pool η Hlive).
  Qed.

  Lemma execute kind x w :
    let answer := IteratorProgram.run p kind x w in
    hold x -∗ runtime w None ==∗
      hold x ∗ refs answer.1 ∗ runtime answer.2 (pending answer.1).
  Proof.
    iIntros (answer) "Hx Hw". iPoseProof implementation as "#H".
    iPoseProof ("H" $! kind x w with "Hx Hw") as "Hrun".
    iMod (realize kind x _ with "Hrun") as (out) "Hrun".
    iDestruct "Hrun" as (last Hstep) "([Hx Hr] & Hw)".
    apply (IteratorProgram.run_ok p kind x w) in Hstep as [-> ->]. by iFrame.
  Qed.
End Program.
