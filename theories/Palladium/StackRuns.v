From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import Lockstep FrameExecution StackWP.

Section Runs.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation lang := (stack_language p).
  Local Notation side := (stack_sequence p).
  Local Notation result := (api_result Id E).
  Local Notation state := (W * option E)%type.
  Local Notation final := CallStack.Finished.

  Definition stack_terminates (q : control Id E C K) (σ : state) (out : result) (after : W) :=
    ∃ n, nsteps (Λ:=lang) n ([q],σ) [] ([final out],(after,pending out)).

  Lemma precede_stack q σ next τ out after :
    stack_step p q σ next τ ->
    stack_terminates next τ out after -> stack_terminates q σ out after.
  Proof.
    intros Hstep [n Hrun]. exists (S n). apply (sequential_more side). by exists next, τ.
  Qed.

  Lemma return_to_caller c σ r w ks out after :
    body_run p c σ r w ->
    stack_terminates (Returning r ks) (w,pending r) out after ->
    stack_terminates (Executing c ks) σ out after.
  Proof.
    intros Hbody. revert ks.
    induction Hbody as [c σ v u Hreply|c σ next u err v a Hmove _ IH|
      c σ f xs k u v mid r last Hcall _ IHcall _ IHresume]; intros ks Hrest.
    - exact (precede_stack _ _ _ _ _ _ (BodyStep p c ks _ _ _ Hreply) Hrest).
    - eapply precede_stack; first exact (BodyStep p c ks _ _ _ Hmove). by apply IH.
    - eapply precede_stack; first exact (BodyStep p c ks _ _ _ Hcall).
      eapply precede_stack; first apply EnterBody. apply IHcall.
      eapply precede_stack; first apply ResumeBody. by apply IHresume.
  Qed.

  Lemma return_stack ks r w out after :
    finish_stack p ks r w out after ->
    stack_terminates (Returning r ks) (w,pending r) out after.
  Proof.
    induction ks as [|k ks IH] in r, w |- *.
    - intros [-> ->]. eapply precede_stack; first apply FinishBody. exists 0. constructor.
    - intros (v & mid & Hbody & Hrest).
      eapply precede_stack; first apply ResumeBody.
      eapply return_to_caller; [exact Hbody|by apply IH].
  Qed.

  (* The finite call relation and the machine agree, including when
     execution starts in a suspended caller rather than an empty stack. *)
  Theorem stack_termination q σ out after :
    stack_terminates q σ out after <-> stack_result p q σ out after.
  Proof.
    split.
    - intros [n Hsteps]. induction n as [|n IH] in q, σ, Hsteps |- *.
      + inversion Hsteps; subst. by split.
      + apply (sequential_more side) in Hsteps as (next & τ & Hmove & Hrest).
        eapply stack_result_step; [exact Hmove|by apply IH].
    - destruct q as [f xs ks|c ks|r ks|r], σ as [w err].
      + intros [He (v & mid & Hbody & Hrest)]. simpl in He. subst err.
        eapply precede_stack; first apply EnterBody.
        eapply return_to_caller; [exact Hbody|by apply return_stack].
      + intros (v & mid & Hbody & Hrest).
        eapply return_to_caller; [exact Hbody|by apply return_stack].
      + intros [He Hrest]. simpl in He. subst err. by apply return_stack.
      + intros [-> ->]. exists 0. constructor.
  Qed.

  Corollary call_termination f xs w out after :
    stack_terminates (Dispatching f xs []) (w,None) out after <->
    call (stack_semantics p) f xs w out after.
  Proof. by rewrite stack_termination dispatch_result. Qed.
End Runs.
