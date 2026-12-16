From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.

(* Local runs stop at the participant boundary. Every nested request
   uses the supplied relation, while the surrounding code still has to
   execute all of its own steps, including the resumed continuation. *)
Section Local.
  Context {W Id E Label C K : Type}.
  Variable part : participant W Id E Label C K.
  Variable calls : positional W Id E.

  Inductive local_run : C -> W * option E -> api_result Id E -> W -> Prop :=
  | LocalReply c σ out after :
      move part c σ (Respond out) after ->
      local_run c σ out after
  | LocalNext c σ q u err out after :
      move part c σ (Continue q err) u ->
      local_run q (u,err) out after ->
      local_run c σ out after
  | LocalRequest c σ f xs k u r mid out after :
      move part c σ (Request f xs k) u ->
      calls f xs u r mid ->
      local_run (restore part k r) (mid,pending r) out after ->
      local_run c σ out after.

  Definition local_entry key : positional W Id E :=
    λ f xs w, local_run (launch part key f xs) (w,None).
End Local.

Section Induction.
  Context {W Id E Frame Native A B C D : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).

  Definition local_body (calls : positional W Id E) (c : A + C) :=
    match c with
    | inl a => local_run python calls a
    | inr b => local_run native calls b
    end.

  Definition local_dispatch (calls : positional W Id E) : positional W Id E :=
    λ f xs w, local_body calls (begin_body p (choose f xs w) f xs) (w,None).

  (* A common induction rule for mutually recursive languages. A
     participant need only prove its property under the assumption
     that it holds for the strictly smaller completed calls it made. *)
  Lemma body_induction (P : positional W Id E) :
    (∀ f xs w r u, local_dispatch P f xs w r u -> P f xs w r u) ->
    ∀ c σ out after, body_run p c σ out after -> local_body P c σ out after.
  Proof.
    intros Hclosed c σ out after H.
    induction H as [c s r u H|c s q u err r t H _ IH|
      c s f xs k u v mid r t H _ IHcall _ IH]; destruct c as [a|b];
      destruct H as ([next err'|g ys slot|reply] & Hstep & Hact); try discriminate.
    - injection Hact as <-. by apply LocalReply.
    - injection Hact as <-. by apply LocalReply.
    - injection Hact as -> ->. by eapply LocalNext.
    - injection Hact as -> ->. by eapply LocalNext.
    - injection Hact as <- <- ->. eapply LocalRequest; [exact Hstep|by apply Hclosed|exact IH].
    - injection Hact as <- <- ->. eapply LocalRequest; [exact Hstep|by apply Hclosed|exact IH].
  Qed.

  Theorem call_induction (P : positional W Id E) :
    (∀ f xs w r u, local_dispatch P f xs w r u -> P f xs w r u) ->
    ∀ f xs w r u, call m f xs w r u -> P f xs w r u.
  Proof.
    intros H f xs w r u Hrun. apply H. by apply body_induction.
  Qed.

  Lemma local_body_sound (P : positional W Id E) :
    (∀ f xs w r u, P f xs w r u -> call m f xs w r u) ->
    ∀ c σ r u, local_body P c σ r u -> body_run p c σ r u.
  Proof.
    intros Hcalls [a|b] σ r u Hrun; cbn [local_body] in Hrun.
    - induction Hrun as [c s r u H|c s q u err r t H _ IH|
        c s f xs k u v mid r t H Hcall _ IH].
      + constructor. by exists (Respond r).
      + eapply (BodyNext _ _ _ (inl q) u err); last done. by exists (Continue q err).
      + eapply (BodyCall _ _ _ f xs (inl k) u v mid); [|by apply Hcalls|exact IH].
        by exists (Request f xs k).
    - induction Hrun as [c s r u H|c s q u err r t H _ IH|
        c s f xs k u v mid r t H Hcall _ IH].
      + constructor. by exists (Respond r).
      + eapply (BodyNext _ _ _ (inr q) u err); last done. by exists (Continue q err).
      + eapply (BodyCall _ _ _ f xs (inr k) u v mid); [|by apply Hcalls|exact IH].
        by exists (Request f xs k).
  Qed.

  Theorem completed_fixpoint f xs w out after :
    call m f xs w out after <-> local_dispatch (call m) f xs w out after.
  Proof.
    have Hclosed : ∀ f xs w r u, local_dispatch (call m) f xs w r u -> call m f xs w r u.
    { intros g ys v r u H. by eapply local_body_sound; [|exact H]. }
    split; last by apply Hclosed. by apply body_induction.
  Qed.
End Induction.
