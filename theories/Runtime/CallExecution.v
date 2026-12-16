From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.

(* The least relation of completed calls. Each Request must have a
   completed callee and a completed resumption, even on exceptions.
   A cycle of calls with no return cannot justify its own outcome. *)
Section Semantics.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation result := (api_result Id E).
  Local Notation state := (W * option E)%type.
  Local Notation start f xs w := (begin_body p (select p f xs w) f xs).

  Inductive body_run : C -> state -> result -> W -> Prop :=
  | BodyReply c σ out after :
      progress_body p c σ (Respond out) after ->
      body_run c σ out after
  | BodyNext c σ next w err out after :
      progress_body p c σ (Continue next err) w ->
      body_run next (w,err) out after ->
      body_run c σ out after
  | BodyCall c σ f xs k w r mid out after :
      progress_body p c σ (Request f xs k) w ->
      body_run (start f xs w) (w,None) r mid ->
      body_run (resume_body p k r) (mid,pending r) out after ->
      body_run c σ out after.

  Definition stack_semantics : call_semantics W Id E Frame Native :=
    CallSemantics (select p) (λ key f xs w, body_run (begin_body p key f xs) (w,None)).

  Fixpoint finish_stack (ks : list K) (r : result) (w : W) (out : result) (after : W) :=
    match ks with
    | [] => r = out ∧ w = after
    | k :: tail =>
        ∃ v mid, body_run (resume_body p k r) (w,pending r) v mid ∧
          finish_stack tail v mid out after
    end.

  Definition run_with_stack c σ ks out after :=
    ∃ r w, body_run c σ r w ∧ finish_stack ks r w out after.

  Definition stack_result (q : control Id E C K) (σ : state) out after :=
    match q with
    | Dispatching f xs ks => σ.2 = None ∧ run_with_stack (start f xs σ.1) σ ks out after
    | Executing c ks => run_with_stack c σ ks out after
    | Returning r ks => σ.2 = pending r ∧ finish_stack ks r σ.1 out after
    | Finished r => r = out ∧ σ = (after,pending out)
    end.

  Lemma stack_result_step q σ next τ out after :
    stack_step p q σ next τ ->
    stack_result next τ out after ->
    stack_result q σ out after.
  Proof.
    destruct 1 as [f xs ks w|c ks σ [next err|f xs k|r] w Hstep|k ks w r|w r].
    - by intros H; split.
    - intros (r & u & Hrun & Hrest). exists r, u.
      split; last done. by eapply BodyNext.
    - intros [_ (v & mid & Hcall & r & u & Hresume & Hrest)]. exists r, u.
      split; last done. by eapply BodyCall.
    - intros [_ Hrest]. exists r, w. split; [by constructor|done].
    - by intros H; split.
    - intros [-> [= ->]]. by repeat split.
  Qed.

  Lemma dispatch_result f xs w out after :
    stack_result (Dispatching f xs []) (w,None) out after <->
    call stack_semantics f xs w out after.
  Proof.
    split.
    - by intros [_ (r & u & Hrun & -> & ->)].
    - intros Hrun. split; first done. exists out, after. by repeat split.
  Qed.
End Semantics.
