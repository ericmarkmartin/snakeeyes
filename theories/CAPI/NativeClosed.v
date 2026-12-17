From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution ParticipantRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeActions NativeRuns.

(* A closed Caesium proof rules out every external call, including
   imports offered by a surrounding program. Caesium has no instruction
   spawning a new thread and emits no observations. *)
Lemma native_sequential (e : runtime_expr) σ obs q τ forks :
  language.prim_step (l:=c_lang) e σ obs q τ forks ->
  obs = [] ∧ forks = [].
Proof.
  intros H. destruct H as [K e' q' _ _ H].
  destruct H as [a s o b t fs H | a rf s o b t fs H | s];
    [destruct H | destruct H | ]; done.
Qed.

Lemma native_erased e σ q τ :
  c_step e σ q τ ->
  language.erased_step (Λ:=c_lang) ([e],σ) ([q],τ).
Proof.
  intros H. exists []. by eapply (language.step_atomic (Λ:=c_lang) e σ q τ [] [] []).
Qed.

Lemma native_after_step e σ q τ φ :
  adequate (Λ:=c_lang) NotStuck e σ φ -> c_step e σ q τ ->
  adequate (Λ:=c_lang) NotStuck q τ φ.
Proof.
  rewrite !adequate_alt. intros Hsafe Hstep threads υ Hrun.
  apply Hsafe. eapply rtc_l; last done. by apply native_erased.
Qed.

Lemma native_progress e σ φ :
  adequate (Λ:=c_lang) NotStuck e σ φ ->
  (∃ v, e = of_val v ∧ φ v σ) ∨ ∃ q τ, c_step e σ q τ.
Proof.
  intros [Hdone Hsafe].
  destruct (Hsafe [e] σ e eq_refl ltac:(done) ltac:(by left))
    as [[v Hv] | (obs & q & τ & forks & Hstep)].
  - apply language.of_to_val in Hv. subst e. left. exists v. split; first done.
    by apply (Hdone []).
  - destruct (native_sequential _ _ _ _ _ _ Hstep) as [-> ->]. right. by exists q, τ.
Qed.

(* Finite instruction paths remain separate from safety. A verified
   call may diverge, for example after a failed stack allocation. *)
Inductive native_path : runtime_expr -> state -> val -> state -> Prop :=
| PathDone v σ : native_path (of_val v) σ v σ
| PathStep e σ q τ v υ :
    c_step e σ q τ -> native_path q τ v υ -> native_path e σ v υ.

Lemma native_path_result e σ v τ φ :
  adequate (Λ:=c_lang) NotStuck e σ φ -> native_path e σ v τ -> φ v τ.
Proof.
  intros Hsafe Hpath. induction Hpath.
  - by apply (adequate_result _ _ _ _ Hsafe []).
  - apply IHHpath. by eapply native_after_step.
Qed.

Section Closed.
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
  Implicit Types (r : api_result Id Id).

  Lemma path_run e σ w r τ :
    native_path e σ (exit_value ptr r) τ ->
    run e ((w,σ),pending r) r (w,τ).
  Proof.
    intros H. remember (exit_value ptr r) as v. induction H.
    - subst v. by apply BodyReply; exists (Respond r); split; first constructor.
    - eapply BodyNext; last by apply IHnative_path.
      exists (Continue (Running q) (pending r)). split; last done. by apply Instruction.
  Qed.

  (* Even when other code in the same stack can import or reenter,
     this verified evaluation consists entirely of real C steps. *)
  Lemma closed_run e σ w err r after φ :
    adequate (Λ:=c_lang) NotStuck e σ φ ->
    run e ((w,σ),err) r after ->
    ∃ τ, after = (w,τ) ∧ err = pending r ∧ native_path e σ (exit_value ptr r) τ ∧
      φ (exit_value ptr r) τ.
  Proof.
    intros Hsafe Hrun. remember (inr (Running e)) as c.
    remember ((w,σ),err) as s. revert e σ Heqc Heqs Hsafe.
    induction Hrun as [a s r u H|a s b u o r t H Hnext IH|
      a s f xs k u v mid r last H Hcall IHcall Hresume IH]; intros e σ -> -> Hsafe;
      destruct H as (act & Hmove & Heq).
    - destruct act; try discriminate. injection Heq as ->.
      inversion Hmove; subst.
      eexists. split; first done. split; first done. split; first constructor.
      by apply (adequate_result _ _ _ _ Hsafe []).
    - destruct (native_progress _ _ _ Hsafe) as [(v & -> & _)|(q & τ & Hstep)].
      { inversion Hmove; subst; try discriminate.
        all: try match goal with H : c_step _ _ _ _ |- _ => apply outside_value in H; discriminate end.
        all: match goal with H : plug ?K (invoke_c ?a ?vs) = _ |- _ =>
          have Hnv := call_nonvalue K a vs; rewrite H in Hnv; discriminate end. }
      apply (internal_action ptr imports fallback _ _ _ _ _ _ _ _ Hstep) in Hmove
        as (q' & τ' & H' & -> & ->).
      injection Heq as -> ->.
      destruct (IH q' τ' eq_refl eq_refl (native_after_step _ _ _ _ _ Hsafe H'))
        as (υ & Hout & Herr & Hpath & Hφ).
      exists υ. repeat split; try done. exact (PathStep _ _ _ _ _ _ H' Hpath).
    - destruct (native_progress _ _ _ Hsafe) as [(val & -> & _)|(q & τ & Hstep)].
      { destruct act; try discriminate. inversion Hmove; subst.
        match goal with H : plug ?K (invoke_c ?a ?vs) = _ |- _ =>
          have Hnv := call_nonvalue K a vs; rewrite H in Hnv; discriminate end. }
      apply (internal_action ptr imports fallback _ _ _ _ _ _ _ _ Hstep) in Hmove
        as (q' & τ' & H' & -> & ->). discriminate.
  Qed.
End Closed.
