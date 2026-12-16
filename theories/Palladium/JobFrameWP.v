From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  SequentialEmbedding StackWP Phases PhaseWP PhaseRuns JobFrame JobFrameRuns.

Section Task.
  Context {W Id E Frame Native R C K Label : Type}.
  Local Notation state := (W * option E)%type.
  Variable p : procedures W Id E Frame Native C K.
  Variable job : Label -> Id -> list Id -> sequential_job state R.
  Variable reply : R -> api_result Id E.
  Variable bind : task_embedding p job reply.
  Local Notation seq := (stack_sequence p).
  Variable key : Label.
  Context `{!invGS Σ, !ghost_varG Σ state}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation m := (stack_semantics p).

  Lemma wp_task f xs ks Φ :
    job_wp δ (job key f xs) (λ answer, |==> ∃ u,
      token (u,pending (reply answer)) ∗
      (token (u,pending (reply answer)) -∗ wp (Returning (reply answer) ks) Φ)) -∗
    wp (Executing (install_code bind (task_start job key f xs)) ks) Φ.
  Proof.
    iIntros "Hjob".
    iApply (sequential_bind _ seq _ δ _ Φ (task_context p job reply bind key f xs ks)).
    iApply (sequential_wand with "Hjob"). iIntros (answer) "H".
    iApply sequential_update. iMod "H" as (u) "[Ht Hk]". iModIntro.
    have Hv := to_of_val (Λ:=sequential_language (job_machine (job key f xs))) answer.
    iApply (wp_execute p δ _ ks _ Φ with "Ht").
    { exists (Respond (reply answer)),u.
      by apply (task_result p job reply bind key f xs _ _ _ _ _ Hv). }
    iIntros (cmd v Hmove) "Ht".
    apply (task_result p job reply bind key f xs _ _ _ _ _ Hv) in Hmove as [[= ->] ->].
    iModIntro. by iApply "Hk".
  Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation rt := (physical δ runtime).

  (* The private result may include local slots and additional
     observations. Only [reply] crosses the participant boundary.
     The caller keeps its original loans on every outcome. *)
  Definition task_post f xs w answer : iProp Σ :=
    (∃ u, ⌜job_finishes (job key f xs) (w,None) answer (u,pending (reply answer))⌝ ∗
       hold f ∗ positional_refs hold xs ∗ success_refs hold (reply answer) ∗
       rt u (pending (reply answer)))%I.

  Definition selected_task (selected : Id -> list Id -> W -> Prop) : iProp Σ :=
    (□ ∀ f xs w, ⌜selected f xs w⌝ -∗
      hold f -∗ positional_refs hold xs -∗ rt w None -∗
      job_wp δ (job key f xs) (λ answer, |==> task_post f xs w answer))%I.

  Variable tag : destination Frame Native.
  Hypothesis Hbegin : ∀ f xs, begin_body p tag f xs = install_code bind (task_start job key f xs).
  Theorem task_entry :
    selected_task (λ f xs w,select p f xs w = tag) -∗
    body_spec m rt hold tag (stack_body p δ tag).
  Proof.
    iIntros "#Htask !>" (f xs w Hsel) "Hf Hxs Hw".
    iIntros (ks Φ) "Hcont".
    rewrite /= Hbegin.
    iApply wp_task.
    iApply (sequential_wand with "(Htask [//] Hf Hxs Hw)").
    iIntros (answer) "H". iMod "H" as (u Hrun) "(Hf & Hxs & Hout & Ht & Hu)". iModIntro.
    iExists u. iFrame "Ht". iIntros "Ht".
    iApply "Hcont". iExists u. iSplit.
    { iPureIntro. apply (task_run p job reply bind key f xs). by exists answer. }
    by iFrame.
  Qed.
End Task.

Section Bindings.
  Context {W Id E Frame Native R C K : Type}.
  Local Notation state := (W * option E)%type.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable job : Frame -> Id -> list Id -> sequential_job state R.
  Variable reply : R -> api_result Id E.
  Variable native : participant W Id E (option Native) C K.
  Variable key : Frame.
  Local Notation p := (mixed choose (job_participant job reply) native).
  Context `{!invGS Σ, !ghost_varG Σ state}.
  Variable δ : gname.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.

  Definition task_spec := selected_task job reply key δ runtime hold
    (λ f xs w,choose f xs w = PythonFrame key).

  Theorem task_body :
    task_spec -∗ body_spec (stack_semantics p) (physical δ runtime) hold
      (PythonFrame key) (stack_body p δ (PythonFrame key)).
  Proof.
    apply (task_entry p job reply (python_jobs choose job reply native) key δ runtime hold).
    done.
  Qed.
End Bindings.

Section Native.
  Context {W Id E Frame Native R C K : Type}.
  Local Notation state := (W * option E)%type.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame C K.
  Variable job : option Native -> Id -> list Id -> sequential_job state R.
  Variable reply : R -> api_result Id E.
  Variable key : option Native.
  Local Notation p := (mixed choose python (job_participant job reply)).
  Context `{!invGS Σ, !ghost_varG Σ state}.
  Variable δ : gname.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.

  Definition native_task_spec := selected_task job reply key δ runtime hold
    (λ f xs w,choose f xs w = native_tag key).

  Theorem native_task_body :
    native_task_spec -∗ body_spec (stack_semantics p) (physical δ runtime) hold
      (native_tag key) (stack_body p δ (native_tag key)).
  Proof.
    apply (task_entry p job reply (native_jobs choose python job reply) key δ runtime hold).
    by destruct key.
  Qed.
End Native.
