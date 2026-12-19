From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution ParticipantRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeClosed.

(* An immediate resolution has no C steps. A deferred resolution must
   take an actual path through the installed functions. Its C result
   is discarded, but its changes to the caller's state are retained. *)
Definition completion_run (code : option runtime_expr) σ τ :=
  match code with
  | None => τ = σ
  | Some e => ∃ v, native_path e σ v τ
  end.

Definition completion_safe (code : option runtime_expr) σ (post : state -> Prop) :=
  match code with
  | None => post σ
  | Some e => adequate (Λ:=c_lang) NotStuck e σ (λ _ τ, post τ)
  end.

Lemma completion_result code σ τ post :
  completion_safe code σ post -> completion_run code σ τ -> post τ.
Proof.
  destruct code as [e|].
  - intros H [v Hr]. exact (native_path_result _ _ _ _ _ H Hr).
  - by intros H ->.
Qed.

Section Paths.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : resolution (W * state) Id.
  Local Notation native := (native_with_resolver ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation run e r := (body_run p (inr (Completing e r))).

  Lemma path_completion e σ w r v τ :
    native_path e σ v τ -> run e r ((w,σ),None) r (w,τ).
  Proof.
    intros H. induction H.
    - apply (run_native_reply choose python native). apply CompletionDone.
    - eapply (run_native_next choose python native); last exact IHnative_path.
      by apply CompletionStep.
  Qed.

  Lemma completion_path e σ w r out after :
    run e r ((w,σ),None) out after ->
    out = r ∧ ∃ τ v, after = (w,τ) ∧ native_path e σ v τ.
  Proof.
    intros Hrun. remember (inr (Completing e r)) as c.
    remember ((w,σ),None) as s. revert e σ Heqc Heqs.
    induction Hrun as [a s x u H|a s b u o x t H Hnext IH|
      a s f xs k u v mid x last H Hcall IHcall Hresume IH]; intros e σ -> ->;
      destruct H as (act & Hmove & Heq); inversion Hmove; subst; try discriminate.
    - injection Heq as ->. split; first done. do 2 eexists. split; [done|constructor].
    - injection Heq as -> ->.
      destruct (IH _ _ eq_refl eq_refl) as (-> & υ & value & -> & Hpath).
      split; first done. exists υ,value. split; first done. by eapply PathStep.
  Qed.

  Theorem resolution_run f xs w σ out u τ :
    enter m OtherEntry f xs (w,σ) out (u,τ) <->
    ∃ code ρ, fallback f xs (w,σ) (out,code) (u,ρ) ∧ completion_run code ρ τ.
  Proof.
    change (body_run p (inr (Missing f xs)) ((w,σ),None) out (u,τ) <->
      ∃ code ρ, fallback f xs (w,σ) (out,code) (u,ρ) ∧ completion_run code ρ τ).
    rewrite (unfold_native choose python native). split.
    - intros (act & [y ρ] & Hmove & Hrest). inversion Hmove; subst.
      + destruct Hrest as [-> [= -> ->]]. by exists None,τ.
      + destruct (completion_path _ _ _ _ _ _ Hrest) as (-> & t & v & [= -> ->] & Hpath).
        exists (Some e),ρ. split; [eassumption|by exists v].
    - intros ([e|] & ρ & Hplan & Hpath).
      + destruct Hpath as [v Hpath]. exists (Continue (Completing e out) None),(u,ρ).
        split; first by apply StartCompletion. by eapply path_completion.
      + cbn [completion_run] in Hpath. subst ρ. exists (Respond out),(u,τ). split; last done. by apply Unavailable.
  Qed.
End Paths.
