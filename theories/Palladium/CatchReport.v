From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects Errors
  ExceptionFields ExceptionStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets
  Segment FrameControl InlineExpression ScopedCompletion StackFailure StatementSlots
  StatementGraph StatementLink StatementConclusion StatementRaise WithTailRuns PrimitiveJob
  CatchStack CatchHeap CatchHeapWP CatchProgram CatchResult CatchReady CatchSafety
  CaptureReport CaptureGraph CaptureStatement.

Local Open Scope nat_scope.

(* This is a read projection. There are no writes through this
   model. The replacement exception's stored context is an actual
   strong edge in the checked handler graph. *)
Definition catch_fields : field_model link_world nat nat := {|
  view := catch_view catch_scope;
  args := λ _ _,35;
  linked := λ which w x, match which with ContextLink => context_of w x | Cause => None end;
  suppressed := λ _ _,false;
  type_name := λ _ _,[];
  is_trace := λ _ _,False;
  install := λ _ _ _ _ _,False;
  release_field := λ _ _ _ _,False;
  bad_trace := λ _ _ _ _,False
|}.

Lemma context_live : field_live catch_heap catch_fields (Link ContextLink).
Proof.
  intros w x e y _.
  change (context_of w e = Some y -> live (catch_heap w) y). unfold context_of.
  destruct (catch_heap w !! e) as [[d|]|] eqn:Hd; try discriminate.
  by apply (attribute_live _ e d context_key _ (catch_closed w) Hd).
Qed.

Lemma pending_instance c e :
  local_pending (catch_result c) = Some e ->
  instance_of (view catch_fields) (catch_after c) e = Some e.
Proof. by destruct c; intros [= <-]. Qed.

Definition context_job x := primitive_job (λ (σ : machine_state link_world nat) v τ,
  v = context_of σ.1 x ∧ τ = σ).

Lemma reads_context `{!invGS Σ, !ghost_varG Σ (machine_state link_world nat)} δ :
  reads_field δ id (λ _,True) catch_fields (Link ContextLink) context_job (Σ:=Σ).
Proof.
  intros x e s err Φ _ Hx.
  have -> : x = e by symmetry; apply (proj1 (instance_sound _ _ _ _ Hx)).
  iIntros "Ht Hk". iApply (wp_primitive _ _ (s,err) with "Ht").
  { by exists (context_of s e),(s,err). }
  iIntros (v τ [-> ->]) "Ht". iModIntro. by iApply ("Hk" $! s with "[] Ht").
Qed.

Definition catch_packet c :=
  capture_packet catch_fields (Link ContextLink) (catch_after c) (local_pending (catch_result c)).
Definition catch_report c := (catch_result c, catch_packet c).
Definition reporting c := observe_job context_job (catch_job (catch_args c)).
Definition report_observation {S} (project : S -> link_world) allowed c :=
  reported project allowed catch_fields (Link ContextLink) (catch_result c) (catch_after c).

Lemma reported_context c :
  catch_packet c =
    match c with
    | NoHit => (Some 13,None)
    | InvalidMember | NestedMember => (Some 16,Some 13)
    | TargetFailure => (Some 17,Some 13)
    | _ => (None,None)
    end.
Proof. by destruct c. Qed.

Lemma context_capture_finishes w err p τ :
  job_finishes (capture_field_job context_job) (w,err) p τ <->
    p = capture_packet catch_fields (Link ContextLink) w err ∧ τ = (w,None).
Proof.
  destruct p as [a b]. rewrite capture_finishes. cbn [fst snd].
  destruct err as [e|]; first rewrite primitive_run.
  all: split; [by intros [-> [-> ->]]|by intros [[= -> ->] ->]].
Qed.

Theorem reporting_finishes c out σ :
  job_finishes (reporting c) (unlinked,None) out σ <->
    out = catch_report c ∧ σ = (catch_after c,None).
Proof.
  destruct out as [r p]. rewrite /reporting observe_finishes. split.
  - intros (mid & Hwork & Hpacket).
    apply catch_finishes in Hwork as [-> ->].
    by apply context_capture_finishes in Hpacket as [-> ->].
  - intros [[= -> ->] ->].
    exists (catch_after c,local_pending (catch_result c)). split; first by apply catch_finishes.
    by apply context_capture_finishes.
Qed.

Local Notation fixed := (fixed_slots catch_identity catch_table).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state link_world nat); handlersΣ nat].

Theorem reporting_safe c :
  let job := reporting c in
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) (unlinked,None)
    (scoped_exit catch_scope catch_heap [] report_output (report_slots fixed)
      (report_observation id (λ _,True) c)).
Proof.
  intro job.
  apply (scoped_completion_safe catch_scope catch_heap [] report_output (report_slots fixed)
    (report_observation id (λ _,True) c) job unlinked (fixed ++ catch_args c)
    resources catch_extra []).
  - apply catch_closed.
  - apply check_roots_exact. by destruct c; vm_compute.
  - by iIntros (γ) "$ _ _".
  - intros Hinv γ η δ.
    iApply (observe_statement_wp γ η δ catch_scope id (λ _,True) catch_heap
      (catch_extra γ) (catch_extra γ) catch_fields (Link ContextLink)
      context_job fixed (catch_args c) unlinked catch_job catch_action
      (catch_result c) (catch_after c) with "[]").
    + intros r u H. by apply (catch_exact c) in H as [-> ->].
    + apply pending_instance.
    + by intros.
    + apply context_live.
    + apply reads_context.
    + iApply checked_catch_wp.
Qed.
