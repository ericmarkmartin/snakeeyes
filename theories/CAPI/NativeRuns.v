From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution ParticipantRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeActions.

Definition reduces (e : runtime_expr) (σ : state) (q : runtime_expr) (τ : state) :=
  ∀ u t, runtime_step e σ [] u t [] <-> u = q ∧ t = τ.

Definition serves {W Id}
    (imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop)
    a vs w err s after :=
  ∀ op u, imports a vs w err op u <-> op = s ∧ u = after.

Section Runs.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional (W * state) Id Id.
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation run e := (body_run p (inr (Running e))).

  Lemma run_instruction K e σ q τ w err out after :
    runtime_step e σ [] q τ [] ->
    run (plug K e) ((w,σ),err) out after <->
    ∃ u t, runtime_step e σ [] u t [] ∧ run (plug K u) ((w,t),err) out after.
  Proof.
    intros Hstep. rewrite (unfold_native choose python native). split.
    - intros (act & u & H & Hrest).
      apply (internal_action ptr imports fallback _ _ _ _ _ _ _ _
        (under_context K _ _ _ _ Hstep)) in H as (next & t & H & -> & ->).
      destruct (focus_step K e σ next t ltac:(by exists σ,q,τ) H) as (v & -> & Hred).
      by exists v,t.
    - intros (u & t & H & Hrest). exists (Continue (Running (plug K u)) err), (w,t).
      split; last done. apply Instruction. by apply under_context.
  Qed.

  Lemma run_reduction K e σ q τ w err out after :
    reduces e σ q τ ->
    run (plug K e) ((w,σ),err) out after <-> run (plug K q) ((w,τ),err) out after.
  Proof.
    intros H. rewrite (run_instruction _ _ _ q τ _ _ _ _ ltac:(by apply H)).
    split.
    - intros (u & t & Hr & Hrun). by apply H in Hr as [-> ->].
    - intros Hrun. exists q,τ. split; last done. by apply H.
  Qed.

  Lemma run_service K a vs σ w err s u out after :
    σ.(st_fntbl) !! a = None -> serves imports a vs w err s u ->
    run (plug K (invoke_c a vs)) ((w,σ),err) out after <->
    match s with
    | Immediate v err' => run (plug K (of_val v)) ((u,σ),err') out after
    | Invoke f xs => ∃ r mid, call m f xs (u,σ) r mid ∧
        run (plug K (of_val (exit_value ptr r))) (mid,pending r) out after
    end.
  Proof.
    intros Haddr Hs. rewrite (unfold_native choose python native). split.
    - intros (act & t & H & Hrest).
      apply (imported_action ptr imports fallback _ _ _ _ _ _ _ _ Haddr) in H
        as (op & v & H & -> & ->). apply Hs in H as [-> ->]. by destruct s.
    - intros H. exists (service_command K s),(u,σ). split; last by destruct s.
      apply (imported_action ptr imports fallback _ _ _ _ _ _ _ _ Haddr).
      exists s,u. split; last done. by apply Hs.
  Qed.

  Lemma run_return r w σ out after :
    run (of_val (exit_value ptr r)) ((w,σ),pending r) out after <->
    out = r ∧ after = (w,σ).
  Proof.
    rewrite (unfold_native choose python native). split.
    - intros (act & u & H & Hrest). apply (returned_action ptr imports fallback) in H as [-> ->].
      by destruct Hrest as [-> ->].
    - intros [-> ->]. exists (Respond r),(w,σ). split; last done. constructor.
  Qed.
  (* Caesium can always refuse a stack allocation. This is its
     non-returning AllocFailed loop, never a Python exception. *)
  Lemma allocation_failed_in K w σ err out after :
    ¬ run (plug K AllocFailed) ((w,σ),err) out after.
  Proof.
    intros Hrun. remember (inr (Running (plug K AllocFailed))) as c.
    remember ((w,σ),err) as s. revert Heqc Heqs.
    induction Hrun as [a s r u H|a s b u e r t H Hnext IH|
      a s f xs k u v mid r last H Hcall IHcall Hresume IH]; intros -> ->;
      destruct H as (act & Hmove & Heq);
      apply (internal_action ptr imports fallback (plug K AllocFailed) σ (plug K AllocFailed) σ w err act u
        (under_context K _ _ _ _ (AllocFailedStep σ))) in Hmove
        as (q & z & Hstep & -> & ->); try discriminate.
    injection Heq as -> ->. apply IH.
    all: destruct (focus_step K AllocFailed σ q z
      ltac:(exists σ,AllocFailed,σ; constructor) Hstep) as (b' & -> & Hred).
    all: inversion Hred; subst; try reflexivity.
    all: match goal with H : to_rtexpr ?x = AllocFailed |- _ => destruct x; discriminate end.
  Qed.

  Lemma allocation_failed w σ err out after :
    ¬ run AllocFailed ((w,σ),err) out after.
  Proof. exact (allocation_failed_in [] w σ err out after). Qed.
End Runs.
