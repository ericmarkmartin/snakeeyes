From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors ExceptionFields.
From SnakeEyes.Iris Require Import Contract Ownership Reference ExceptionFields.
From SnakeEyes.Palladium Require Import Language SequentialWP Phases PhaseWP PhaseRuns
  PrimitiveJob StageJob HandledRead.

(* A caller consumes the pending indicator and, only if it was
   nonempty, reads a field from the exception it now owns. A null
   field is a successful observation. It cannot stand for failure. *)
Section Jobs.
  Context {S Id : Type}.
  Local Notation state := (machine_state S Id).

  Definition take_job := primitive_job
    (λ (σ : state) err τ, err = σ.2 ∧ τ = (σ.1,None)).
  Lemma take_finishes s err v τ :
    job_finishes take_job (s,err) v τ <-> v = err ∧ τ = (s,None).
  Proof. apply primitive_run. Qed.

  Variable getter : Id -> sequential_job state (option Id).
  Definition capture_field_job :=
    stage_job take_job (λ e, map_job (getter e) (pair (Some e)))
      (λ err, match err with Some e => inr e | None => inl (None,None) end).
  Definition observe_job {A} (work : sequential_job state A) :=
    bind_job work (λ answer, map_job capture_field_job (pair answer)).

  Lemma capture_finishes s err pair τ :
    job_finishes capture_field_job (s,err) pair τ <->
    pair.1 = err ∧ match err with
      | Some e => job_finishes (getter e) (s,None) pair.2 τ
      | None => pair.2 = None ∧ τ = (s,None)
    end.
  Proof.
    destruct pair as [v x]. rewrite /capture_field_job stage_finishes. split.
    - intros (out & mid & Hrun & Hnext). apply take_finishes in Hrun as [-> ->].
      destruct err as [e|]; last by destruct Hnext as [[= -> ->] ->].
      apply map_finishes in Hnext as (y & Hread & [= -> ->]). done.
    - intros [Hv H]. change (v = err) in Hv. subst v. cbn in H. exists err,(s,None). split; first by apply take_finishes.
      destruct err as [e|]; last by destruct H as [-> ->].
      apply map_finishes. by exists x.
  Qed.

  Lemma observe_finishes {A} (work : sequential_job state A) σ answer report τ :
    job_finishes (observe_job work) σ (answer,report) τ <->
    ∃ mid, job_finishes work σ answer mid ∧ job_finishes capture_field_job mid report τ.
  Proof.
    rewrite /observe_job bind_finishes. split.
    - intros (r & mid & H & Hmap). apply map_finishes in Hmap as (p & Hp & [= -> ->]).
      by exists mid.
    - intros (mid & H & Hr). exists answer,mid. split; first done.
      apply map_finishes. by exists report.
  Qed.
End Jobs.

Section Interface.
  Context {W S : Type} `{Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state S Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable model : field_model W Id Id.
  Variable key : field.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable getter : Id -> sequential_job (machine_state S Id) (option Id).

  Definition field_receiver (p x : Id) := (⌜p = x⌝ ∗ root γ x)%I.
  Definition capture_packet w (err : option Id) :=
    (err, match err with Some e => stored model key w e | None => None end).

  (* The indicator reference moves to the result. The field read
     supplies a separate reference, even if both identities agree. *)
  Theorem wp_capture w err :
    (∀ e, err = Some e -> instance_of (view model) w e = Some e) ->
    take_spec runtime (optional_identity γ) (job_binding δ (λ _,take_job)) -∗
    getter_spec model runtime field_receiver (optional_identity γ) key
      (job_binding δ getter) -∗ runtime w err -∗
    job_wp δ (capture_field_job getter) (λ r,
      ⌜r = capture_packet w err⌝ ∗ indicator_root γ id r.1 ∗
      indicator_root γ id r.2 ∗ runtime w None).
  Proof.
    iIntros (Hinstance) "#Htake #Hget Hw".
    iApply wp_stage_job.
    iPoseProof ("Htake" $! w err with "Hw") as "H".
    iApply (sequential_wand with "H"). iIntros (got) "[[-> Herr] Hw]".
    destruct err as [e|]; last by iFrame.
    iApply wp_map_job.
    iPoseProof ("Hget" $! e e e w None with "[] [$Herr //] Hw") as "H".
    { iPureIntro. by apply Hinstance. }
    iApply (sequential_wand with "H"). iIntros (x) "([_ He] & [-> Hx] & Hw)".
    by iFrame.
  Qed.
End Interface.
