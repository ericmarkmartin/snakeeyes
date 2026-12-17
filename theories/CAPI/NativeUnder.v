From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution ParticipantRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeActions NativeClosed.

(* A verified C subexpression can execute beneath any surrounding
   C caller. While the subexpression can take a step, the context
   cannot advance independently or intercept one of its calls. *)
Lemma under_step K e σ q τ :
  c_step e σ q τ -> c_step (plug K e) σ (plug K q) τ.
Proof. exact (@language.fill_step c_lang (plug K) (@ectx_language.ectx_lang_ctx c_ectx_lang K)
  e σ [] q τ []). Qed.

Lemma under_step_inv K e σ q τ :
  to_val e = None -> c_step (plug K e) σ q τ ->
  ∃ next, q = plug K next ∧ c_step e σ next τ.
Proof. exact (@language.fill_step_inv c_lang (plug K) (@ectx_language.ectx_lang_ctx c_ectx_lang K)
  e σ [] q τ []). Qed.

Section Under.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional (W * state) Id Id.
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation run e := (body_run p (inr (Running e))).

  Lemma run_path_in K e σ w err v τ r after :
    native_path e σ v τ ->
    run (plug K (of_val v)) ((w,τ),err) r after ->
    run (plug K e) ((w,σ),err) r after.
  Proof.
    intros Hpath Hrun. induction Hpath; first done.
    eapply BodyNext; last by apply IHHpath.
    exists (Continue (Running (plug K q)) err). split; last done.
    apply Instruction. by apply under_step.
  Qed.

  (* The enclosing caller may subsequently use any service and may
     reenter Python. Only the isolated path inherits the C proof. *)
  Theorem run_closed_in K e σ w err r after φ :
    adequate (Λ:=c_lang) NotStuck e σ φ ->
    run (plug K e) ((w,σ),err) r after <->
    ∃ v τ, native_path e σ v τ ∧ φ v τ ∧ run (plug K (of_val v)) ((w,τ),err) r after.
  Proof.
    intros Hsafe. split; last first.
    { intros (v & τ & Hpath & _ & Hrun). by eapply run_path_in. }
    intros Hrun. have Hfull := Hrun.
    remember (inr (Running (plug K e))) as c. remember ((w,σ),err) as s.
    revert e σ Heqc Heqs Hsafe Hfull.
    induction Hrun as [a s r u H|a s b u o r t H Hnext IH|
      a s f xs k u v mid r last H Hcall IHcall Hresume IH];
      intros e σ -> -> Hsafe Hfull;
      destruct (native_progress _ _ _ Hsafe) as [(value & -> & Hpost)|(q & τ & Hstep)].
    all: try by exists value, σ; split; first constructor.
    all: destruct H as (act & Hmove & Heq);
      apply (internal_action ptr imports fallback _ _ _ _ _ _ _ _
        (under_step K _ _ _ _ Hstep)) in Hmove as (q' & τ' & H' & -> & ->);
      try discriminate.
    injection Heq as -> ->.
    destruct (under_step_inv K _ _ _ _ (outside_value _ _ _ _ Hstep) H') as (next & -> & Hred).
    destruct (IH next τ' eq_refl eq_refl (native_after_step _ _ _ _ _ Hsafe Hred) Hnext)
      as (val & υ & Hpath & Hpost & Hrun).
    exists val,υ. split; last done. by eapply PathStep.
  Qed.
End Under.
