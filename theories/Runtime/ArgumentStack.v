From Stdlib Require Import Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Calls Objects Methods VectorArguments
  VectorCall VectorForward ForwardCall VariadicCalls ObjectArguments StackCall.

(* Only large calls allocate an argument area. The release follows
   either callback exit and precedes the release of a selected method. *)
Definition using_area {W A E} (mem : stack_memory W E) (n : nat)
    (call : effect W A E) : effect W A E :=
  if bool_decide (n ≤ 5)%nat then call
  else chain (reserve mem n) (λ _, cleanup (free mem) n call).

Lemma local_area {W A E} (mem : stack_memory W E) n (call : effect W A E) :
  n ≤ 5 -> using_area mem n call = call.
Proof. intros H. by rewrite /using_area bool_decide_true. Qed.

Lemma area_error {W A E} (mem : stack_memory W E) n (call : effect W A E) w e next :
  5 < n -> effect_at (reserve mem n) w (Raised e) next ->
  effect_at (using_area mem n call) w (Raised e) next.
Proof.
  intros Hn Hfail. rewrite /using_area bool_decide_false; first lia.
  by apply chain_error_at.
Qed.

Section Objects.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.

  Definition buffered f a :=
    using_area mem (positional_count a) (direct v f a).

  Definition route kind :=
    match kind with
    | FunctionEntry => buffered
    | MethodEntry => with_lookup v buffered
    end.

  Definition invoke_stack kind := through kind (route kind).

  Lemma forwarding_size (x : Id) a p :
    positional_count (forwarded_args x a p) =
      if p.2 then S (positional_count a) else positional_count a.
  Proof. by rewrite forwarded_shape; destruct p as [f []]. Qed.

  Lemma local_forward x a :
    fits_stack true (positional_count a) ->
    ∀ p, pass_target v buffered x a p = forward v x a p.
  Proof.
    intros Hcount p. rewrite -pass_direct /pass_target /buffered local_area; last done.
    rewrite forwarding_size. unfold fits_stack in Hcount. destruct p as [f []]; simpl; lia.
  Qed.

  Theorem small_stack kind xs w out after :
    allowed v kind w xs ->
    invoke_stack kind xs w out after <-> invoke_objects v kind xs w out after.
  Proof.
    destruct kind, xs as [|x xs]; try done.
    - intros Hfit. change (using_area mem (length xs) (direct v x (VectorArgs xs [])) w out after <->
        direct v x (VectorArgs xs []) w out after).
      by rewrite local_area.
    - destruct xs as [|name xs]; first done. intros [Hfit _].
      change (chain (lookup_method v x name) (pass_target v buffered x (VectorArgs xs [])) w out after <->
        chain (lookup_method v x name) (forward v x (VectorArgs xs [])) w out after).
      split; intros ([p|e] & mid & Hlook & Hcall); [exists (Returned p),mid|by exists (Raised e),mid|
        exists (Returned p),mid|by exists (Raised e),mid]; split; try done.
      + by rewrite (local_forward x (VectorArgs xs []) Hfit) in Hcall.
      + by rewrite (local_forward x (VectorArgs xs []) Hfit).
  Qed.
End Objects.
