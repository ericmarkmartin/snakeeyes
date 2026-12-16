From Stdlib Require Import String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace ExceptionStack
  Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Language Expression ExpressionExact ExpressionFrame
  FrameControl FrameSteps FrameChecked FrameExact ReturnInvoke StackRuns Phases PhaseRuns
  JobFrame JobFrameRuns HandledRead HandledTask SavedGlobalModel PrimitiveJob StageJob.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* def inspect(reader):
       return reader()

   Only object 52 with no arguments is the known exception reader.
   Object 55 returns a different value. Calls outside these profiles
   use the explicit fallback error. *)
Definition inspect_frame (_ : unit) : expression_body string nat :=
  Body 54 ["reader"] (Pools [] [])
    (Expr.Return (Expr.Call (Expr.Local "reader") [])).

Definition inspect_heap : object_heap nat :=
  <[0 := Some global_meta]>
  (<[53 := Some (global_plain [54])]>
   (gset_to_gmap (Some (global_plain [])) ({[6;12;13;16;17;52;54;55;56;57;58]} : gset nat))).

Lemma inspect_closed : heap_closed inspect_heap.
Proof. apply check_closed_exact. by vm_compute. Qed.

Definition inspect_api {W : Type} : expression_runtime W nat :=
  ExpressionRuntime (λ _, impossible_effect) (λ _ _, impossible_effect)
    (λ _ _, impossible_effect) 100%Z (λ _,impossible_effect) (λ _,impossible_effect).
Definition choose_reader {W Label} (tag : Label) (f : nat) (xs : list nat) (_ : W) : destination unit Label :=
  if bool_decide (f = 53 ∧ length xs = 1) then PythonFrame tt else
  if bool_decide (f = 52 ∧ xs = []) then NativeEntry tag else OtherEntry.
Definition inspect_route {W} := choose_reader (W:=W) tt.

Definition inspect_fallback (f : nat) (xs : list nat) : api_result nat nat :=
  if bool_decide (f = 55 ∧ xs = []) then Returned 6 else Raised 13.
Definition inspect_answer f (s : handler_stack nat) :=
  if bool_decide (f = 52) then Returned (default 12 (visible_handler s)) else inspect_fallback f [].

Lemma inspect_checked_at {W Label} (tag : Label) key f xs (w : W) :
  choose_reader tag f xs w = PythonFrame key ->
  check_frame (inspect_frame key) (length xs) = true ∧
  Forall (live inspect_heap) (body_roots (inspect_frame key)).
Proof.
  intros H. destruct key. unfold choose_reader in H.
  case_bool_decide as Hparams; last by case_bool_decide. destruct Hparams as [_ Hlen].
  split; first by rewrite Hlen. apply check_roots_exact. by vm_compute.
Qed.

Lemma inspect_checked {W} key f xs (w : W) :
  inspect_route f xs w = PythonFrame key ->
  check_frame (inspect_frame key) (length xs) = true ∧
  Forall (live inspect_heap) (body_roots (inspect_frame key)).
Proof. apply inspect_checked_at. Qed.

(* Native dispatch records the active scope in its selected label.
   The label is justified at the call site and cannot be chosen by
   the statement as a way to impersonate a different handler. *)
Definition scope_reader W := handler_stack nat -> sequential_job (machine_state W nat) (option nat).
Definition exact_reads {W} (reader : scope_reader W) w :=
  ∀ s x u, PhaseRuns.job_finishes (reader s) (w,None) x (u,None) <->
    x = visible_handler s ∧ u = w.

Section Selected.
  Context {W Label : Type}.
  Variable tag : Label.
  Variable readers : Label -> sequential_job (machine_state W nat) (option nat).
  Local Notation selected := (choose_reader (W:=W) tag).
  Local Notation reader := (readers tag).
  Definition methods_by_key (key : option Label) f xs :=
    match key with
    | Some name => map_job (readers name) (optional_as_object 12)
    | None => primitive_job (answer_step (inspect_fallback f xs))
    end.
  Definition inspect_selected := mixed selected (frame_participant inspect_api inspect_frame)
    (job_participant methods_by_key id).
  Local Notation python := (frame_participant (W:=W) inspect_api inspect_frame).
  Local Notation native := (job_participant methods_by_key id).
  Local Notation m := (stack_semantics inspect_selected).

  Lemma inspect_invocation_at f w r u :
    call m 53 [f] w r u <-> call m f [] w r u.
  Proof.
    eapply (python_invoke selected inspect_api inspect_frame native tt) with (mid:=w);
      [done|by eexists; reflexivity|reflexivity|by apply exact_local|apply exact_no_args].
  Qed.

  (* No dependency here on pointer layout, an exception sentinel
     representation, or even a particular implementation language.
     The empty result of the helper becomes a Python object. *)
  Theorem reader_call_at {Frame A B}
      (choose : nat -> list nat -> W -> destination Frame Label)
      (frames : participant W nat nat Frame A B) s f w :
    choose f [] w = (if bool_decide (f = 52) then NativeEntry tag else OtherEntry) ->
    (∀ x u, job_finishes reader (w,None) x (u,None) <->
       x = visible_handler s ∧ u = w) ->
    effect_at (call (stack_semantics (mixed choose frames native)) f []) w (inspect_answer f s) w.
  Proof.
    intros Hsel Hread r u. rewrite /inspect_answer.
    case_bool_decide as Hsame.
    - subst f. rewrite (native_task_call choose frames methods_by_key id (Some tag)
        52 [] w r u Hsel). split.
      + intros (a & Hdone & <-). apply (handled_finishes reader 12 inspect_fallback 52 []) in Hdone as (x & Hx & ->).
        by apply Hread in Hx as [-> ->].
      + intros [-> ->]. eexists. split; last reflexivity.
        apply (handled_finishes reader 12 inspect_fallback 52 []). exists (visible_handler s). split; first by apply Hread. done.
    - rewrite (native_task_call choose frames methods_by_key id None f [] w r u Hsel).
      split.
      + intros (a & Hdone & <-). by apply (other_finishes (readers tag) 12 inspect_fallback f [] w a u) in Hdone.
      + intros [-> ->]. exists (inspect_fallback f []). split; last done. by apply (other_finishes (readers tag) 12 inspect_fallback).
  Qed.

  Theorem inspect_call_at s f w :
    (∀ x u, job_finishes reader (w,None) x (u,None) <->
       x = visible_handler s ∧ u = w) ->
    effect_at (call m f []) w (inspect_answer f s) w.
  Proof.
    apply (reader_call_at selected python). unfold choose_reader.
    repeat case_bool_decide; naive_solver.
  Qed.

  Theorem inspect_outcome_at s f w :
    (∀ x u, job_finishes reader (w,None) x (u,None) <->
       x = visible_handler s ∧ u = w) ->
    effect_at (call m 53 [f]) w (inspect_answer f s) w.
  Proof. intros H r u. by rewrite inspect_invocation_at (inspect_call_at s f w H). Qed.
End Selected.

Section Binding.
  Context {W : Type}.
  Variable reader : sequential_job (machine_state W nat) (option nat).
  Definition inspect_methods := handled_job reader 12 inspect_fallback.
  Definition inspect_program := mixed inspect_route (frame_participant inspect_api inspect_frame)
    (job_participant inspect_methods id).
  Local Notation python := (frame_participant (W:=W) inspect_api inspect_frame).
  Local Notation native := (job_participant inspect_methods id).
  Local Notation m := (stack_semantics inspect_program).

  Lemma inspect_invocation f w r u :
    call m 53 [f] w r u <-> call m f [] w r u.
  Proof. apply (inspect_invocation_at tt (λ _ : unit,reader)). Qed.

  Theorem inspect_outcome s f w :
    (∀ x u, job_finishes reader (w,None) x (u,None) <->
       x = visible_handler s ∧ u = w) ->
    effect_at (call m 53 [f]) w (inspect_answer f s) w.
  Proof. apply (inspect_outcome_at tt (λ _ : unit,reader)). Qed.
End Binding.
