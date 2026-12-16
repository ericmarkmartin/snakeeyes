From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import Lockstep StackWP StackRuns FutureStack FutureLockstep.

Section Agreement.
  Context {W Id E Frame Native C K : Type}.
  Variable p q : procedures W Id E Frame Native C K.
  Variable active : C -> W * option E -> Prop.

  Record stack_agreement := StackAgreement {
    same_entry : ∀ f xs w,
      begin_body p (select p f xs w) f xs = begin_body q (select q f xs w) f xs;
    same_resume : ∀ k out, resume_body p k out = resume_body q k out;
    same_command : ∀ c σ act w, active c σ ->
      (progress_body p c σ act w <-> progress_body q c σ act w)
  }.

  Definition active_point (term : control Id E C K) (σ : W * option E) :=
    match term with Executing c _ => active c σ | _ => True end.

  Lemma follow_step term σ next τ :
    stack_agreement -> active_point term σ ->
    stack_step p term σ next τ -> stack_step q term σ next τ.
  Proof.
    intros [Hentry Hresume Hcmd] Hactive Hstep.
    destruct Hstep as [f xs ks w|c ks σ cmd w Hrun|k ks w out|w out].
    - rewrite Hentry. constructor.
    - constructor. by apply Hcmd.
    - rewrite Hresume. constructor.
    - constructor.
  Qed.
End Agreement.

Section Refinement.
  Context {W Id E Frame Native C K : Type}.
  Variable p q : procedures W Id E Frame Native C K.
  Variable active : C -> W * option E -> Prop.
  Hypothesis Hrules : future_rules p active.
  Hypothesis Hagree : stack_agreement p q active.
  Local Notation good := (future_control p active).
  Local Notation start f xs := (Dispatching f xs []).

  Lemma future_point term σ : good term σ -> active_point active term σ.
  Proof. by destruct term; try done; intros [? _]. Qed.

  Lemma future_forward :
    follows_steps (stack_sequence p) (stack_sequence q) good.
  Proof.
    intros a σ b τ Hgood Hstep. split.
    - exact (follow_step p q active _ _ _ _ Hagree (future_point _ _ Hgood) Hstep).
    - exact (future_preserved p active _ _ _ _ Hrules Hgood Hstep).
  Qed.

  Lemma future_backward :
    follows_steps (stack_sequence q) (stack_sequence p) good.
  Proof.
    have Hrev : stack_agreement q p active.
    { destruct Hagree as [Hentry Hresume Hcmd]. constructor; intros; symmetry; auto. }
    intros a σ b τ Hgood Hstep.
    have H := follow_step q p active _ _ _ _ Hrev (future_point _ _ Hgood) Hstep.
    split; first done. exact (future_preserved p active _ _ _ _ Hrules Hgood H).
  Qed.

  (* Only p supplies the facts about completed calls. Agreement on
     the covered configurations transports every step both ways. In
     particular no circular assumption about q's callees is needed. *)
  Theorem future_steps f xs w n κ ρ :
    nsteps (Λ:=stack_language p) n ([start f xs],(w,None)) κ ρ <->
    nsteps (Λ:=stack_language q) n ([start f xs],(w,None)) κ ρ.
  Proof.
    split; intros H.
    - exact (proj1 (follows_prefix _ _ _ (start f xs) (w,None) _ _ _ future_forward I H)).
    - exact (proj1 (follows_prefix _ _ _ (start f xs) (w,None) _ _ _ future_backward I H)).
  Qed.

  Corollary future_calls f xs w out after :
    call (stack_semantics p) f xs w out after <-> call (stack_semantics q) f xs w out after.
  Proof. rewrite -!call_termination /stack_terminates. by setoid_rewrite future_steps. Qed.

  Theorem future_adequacy f xs w post :
    adequate (Λ:=stack_language p) NotStuck (start f xs) (w,None) post <->
    adequate (Λ:=stack_language q) NotStuck (start f xs) (w,None) post.
  Proof.
    split.
    - by apply (follows_adequacy (stack_sequence p) (stack_sequence q) _ (start f xs) (w,None) post (λ _,eq_refl) future_forward future_backward).
    - by apply (follows_adequacy (stack_sequence q) (stack_sequence p) _ (start f xs) (w,None) post (λ _,eq_refl) future_backward future_forward).
  Qed.
End Refinement.
