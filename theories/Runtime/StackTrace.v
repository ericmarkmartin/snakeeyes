From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods VectorArguments
  VectorCall ForwardCall StackCall ArgumentStack StackScene.

Definition prepare f xs w :=
  if bool_decide (length xs ≤ 5) then call_reply f xs w
  else let r := obtain (length xs) w in
    match r.1 with
    | Raised e => (Raised e,r.2)
    | Returned _ =>
        let a := call_reply f xs r.2 in (a.1,give_back (length xs) (pending a.1) a.2)
    end.

Lemma prepared f xs w :
  effect_at (buffered model memory f (VectorArgs xs [])) w
    (prepare f xs w).1 (prepare f xs w).2.
Proof.
  change (effect_at (using_area memory (length xs) (direct model f (VectorArgs xs [])))
    w (prepare f xs w).1 (prepare f xs w).2).
  rewrite /using_area /prepare.
  destruct (bool_decide (length xs ≤ 5)); first apply exact_direct.
  set n := length xs. have Hreserve : effect_at (reserve memory n) w
    (obtain n w).1 (obtain n w).2 by done.
  destruct (obtain n w) as [[[]|err] mid] eqn:Hget;
    last by apply (chain_error_at _ _ _ _ _ Hreserve).
  apply (chain_success_at _ _ _ _ _ _ _ Hreserve).
  apply (cleanup_at _ _ _ _ _ _ _ (exact_direct f xs mid)).
  have Hmem : n ∈ areas mid.
  { unfold obtain in Hget. destruct (mode w); simplify_eq; simpl; multiset_solver. }
  intros after. split; [by intros [_ H]|by intros H; split].
Qed.

Definition five := [6;6;6;6;6].
Definition words := 6 :: 9 :: five.
Definition method_run w :=
  let r := resolve 6 9 w in
  match r.1 with
  | Raised e => (Raised e,r.2)
  | Returned p =>
      let a := prepare p.1 (if p.2 then 6 :: five else five) r.2 in
      (a.1,log a.2 (DropTarget (selected_target 6 p) (pending a.1)))
  end.

Lemma method_exact w :
  effect_at (invoke_stack model memory MethodEntry words) w
    (method_run w).1 (method_run w).2.
Proof.
  change (effect_at (chain (lookup_method model 6 9)
    (pass_target model (buffered model memory) 6 (VectorArgs five []))) w
      (method_run w).1 (method_run w).2).
  rewrite /method_run. have Hlookup := exact_lookup 6 9 w.
  destruct (resolve 6 9 w) as [[p|err] mid];
    last by apply (chain_error_at _ _ _ _ _ Hlookup).
  apply (chain_success_at _ _ _ _ _ _ _ Hlookup).
  destruct p as [f []]; unfold pass_target.
  - apply (cleanup_at _ _ _ _ _ _ _ (prepared f (6 :: five) mid)). done.
  - apply (cleanup_at _ _ _ _ _ _ _ (prepared f five mid)). done.
Qed.

(* The first lookup invokes a descriptor that replaces itself with a
   function. The second call therefore needs one extra word. *)
Definition finish m :=
  let r := method_run (start m) in
  match r.1 with Returned _ => method_run r.2 | Raised _ => r end.

Definition plain_target := Target 4 None.
Definition bound_target := Target 4 (Some 6).
Definition first_trace err :=
  [ReplaceMethod; Enter 4 five; DropTarget plain_target err].
Definition second_trace err :=
  [Reserve 6; Enter 4 (6 :: five); Free 6 err; DropTarget bound_target err].
Definition expected m :=
  match m with
  | Normal => first_trace None ++ second_trace None
  | LookupFault => [ReplaceMethod]
  | NoSpace => first_trace None ++ [Reserve 6; DropTarget bound_target (Some memory_error)]
  | BodyFault => first_trace (Some call_error)
  | SixFault => first_trace None ++ second_trace (Some call_error)
  end.
Definition returned m :=
  match m with
  | Normal => Returned 6
  | LookupFault => Raised lookup_error
  | NoSpace => Raised memory_error
  | BodyFault | SixFault => Raised call_error
  end.
Definition final m := Scene true m ∅ (expected m).

Theorem execution m : finish m = (returned m,final m).
Proof.
  have Hempty : ((∅ : gmultiset nat) ⊎ {[+ 6 +]}) ∖ {[+ 6 +]} = ∅ by multiset_solver.
  destruct m; try done; unfold finish, method_run, prepare, final;
    cbn; rewrite Hempty; done.
Qed.
