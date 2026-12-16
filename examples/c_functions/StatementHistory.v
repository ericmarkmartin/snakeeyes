From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionFrame
  StatementSlots WithTail Statements StatementRecovery StatementCalls.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds ManagerBounds.

Local Open Scope nat_scope.

(* Changing the result shape and taking a local prefix do not use
   C stack space. The address history of dead temporaries may grow. *)
Lemma history_map {W A B} syms
    (op : W * state -> A -> W * state -> Prop)
    (f : A -> B) (step : W * state -> B -> W * state -> Prop) w mid n a t :
  (∀ σ r u, step (w,σ) r u <-> ∃ x, op (mid,σ) x u ∧ r = f x) ->
  history syms op mid n a t -> history syms step w n (f a) t.
Proof.
  intros Hmap Hrun σ Hlink. destruct (Hrun _ Hlink) as [Hall Hexists]. split.
  - intros r u τ H. apply Hmap in H as (x & Hx & ->).
    by destruct (Hall _ _ _ Hx) as [-> [? ?]].
  - intros Hroom. destruct (Hexists Hroom) as (τ & H & Hp).
    exists τ. split; last done. apply Hmap. by exists a.
Qed.

Section Calls.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Local Notation V := (W * state)%type.
  Variable syms : symbols.
  Variable api : handler_stack Id -> expression_runtime V Id.
  Variable model : handler_stack Id -> context_model V Id Slot Id.
  Variable table : pools Id.

  Lemma history_return_call s (names : list Name) fn arg xs f x w n r t :
    fetch fn (zip names (body_inputs xs)) = Some (ObjectValue f) ->
    fetch arg (zip names (body_inputs xs)) = Some (ObjectValue x) ->
    history syms (call_object (api s) f [x]) w n r t ->
    history syms (evaluate_statement api model table s names
      (Stmt.End (return_call fn arg)) xs) w n (xs,r) t.
  Proof.
    intros Hfn Harg Hrun. refine (history_map _ _ (pair xs) _ _ _ _ _ _ _ Hrun).
    intros σ [ys result] u. rewrite (returning_local_call _ _ _ _ _ _ _ _ _ _ _ _ _ Hfn Harg).
    cbn [fst snd]. split.
    - intros [-> Hr]. by exists result.
    - by intros (a & Hcall & [= -> ->]).
  Qed.
End Calls.

Section Manager.
  Context {W Slot : Type} `{Countable Id}.
  Local Notation V := (W * state)%type.
  Variable syms : symbols.
  Variable model : context_model V Id Slot Id.
  Variable body next : local_effect V Id Id Id.
  Variable old : option nat.
  Variable header : effect V Id Id.
  Variable xs : list Id.
  Local Notation step := (scoped_statement model body next old header xs).
  Local Notation opening := (chain header (enter_context model)).

  Lemma history_no_entry w e u :
    (∀ σ, effect_at opening (w,σ) (Raised e) (u,σ)) ->
    history syms step w 0 (xs,Raised e) u.
  Proof.
    intros Henter. apply history_local. intros σ out t. split.
    - intros (a & mid & Hop & Htail). by apply Henter in Hop as [-> ->].
    - intros Hreply. exists (Raised e),(u,σ). split; last done. by apply Henter.
  Qed.

  (* Three ordinary histories suffice for the body, exit and
     continuation. Their capacities take a maximum because each
     native frame has returned before the next starts. *)
  Lemma history_opened w saved x u n ys reason mid k result ready m current after :
    (∀ σ, effect_at opening (w,σ) (Returned (saved,x)) (u,σ)) ->
    history syms (body (x::xs)) u n (ys,reason) mid ->
    history syms (leave_context model saved reason) mid k result ready ->
    history syms (after_leave next ys result) ready m current after ->
    history syms step w (Nat.max n (Nat.max k m)) (close_slots old current) after.
  Proof.
    intros Hsetup Hb Hl Htail.
    pose (cleanup := λ r : local_result Id Id Id,
      then_history (leave_context model saved r.2) (after_leave next r.1)).
    apply (history_map syms (then_history (body (x::xs)) cleanup)
      (close_slots old) _ _ u).
    - intros σ out t. split.
      + intros (a & v & Hhead & Hrest). apply Hsetup in Hhead as [-> ->].
        destruct Hrest as (zs & r & z & answer & t' & last & Hbody & Hexit & Hnext & ->).
        exists last. split; last done. exists (zs,r),z. split; first done. by exists answer,t'.
      + intros (last & ([zs r] & z & Hbody & answer & t' & Hexit & Hnext) & ->).
        exists (Returned (saved,x)),(u,σ). split; first by apply Hsetup.
        by exists zs,r,z,answer,t',last.
    - apply (history_compose _ _ _ _ _ _ _ _ _ _ Hb).
      exact (history_compose _ _ _ _ _ _ _ _ _ _ Hl Htail).
  Qed.
End Manager.

Section Handler.
  Context {W Id : Type}.
  Local Notation V := (W * state)%type.
  Variable syms : symbols.
  Variable body : local_effect V Id Id Id.
  Variable recover : Id -> local_effect V Id Id Id.
  Local Notation output := (local_result Id Id Id).
  Definition resume_attempt (r : output) v (out : output) t :=
    match r.2 with
    | Returned _ => out = r ∧ t = v
    | Raised e => recover e r.1 v out t
    end.

  Lemma history_attempt xs w n r mid k out u :
    history syms (body xs) w n r mid ->
    history syms (resume_attempt r) mid k out u ->
    history syms (attempt body recover xs) w (Nat.max n k) out u.
  Proof.
    intros Hb Hr.
    apply (history_redirect _ _ (then_history (body xs) resume_attempt) _ w).
    - intros σ a t. split.
      + intros (ys & result & z & Hwork & Hrest). by exists (ys,result),z.
      + intros ([ys result] & z & Hwork & Hrest). by exists ys,result,z.
    - exact (history_compose _ _ _ _ _ _ _ _ _ _ Hb Hr).
  Qed.
End Handler.
