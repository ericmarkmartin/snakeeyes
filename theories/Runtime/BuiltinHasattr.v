From Stdlib Require Import List ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Constants Lookup OptionalStatus.
Import ListNotations.

(* Positional hasattr uses the checked presence operation. A found
   object is discarded before producing a boolean, so this operation
   can return True after a callback removed the attribute. *)
Module BuiltinPresence.
  Section Presence.
    Context {W O E : Type}.
    Variable constants : constant_model W O E.

    Definition boolean (b : bool) := constant_object constants (if b then CTrue else CFalse).

    Definition boxed (out : api_result bool E) : api_result O E :=
      match out with Returned b => Returned (boolean b) | Raised e => Raised e end.

    Lemma boolean_inj b c : boolean b = boolean c -> b = c.
    Proof.
      unfold boolean. intros Heq. apply distinct_constants in Heq. by destruct b,c.
    Qed.

    Lemma boxed_inj a b : boxed a = boxed b -> a = b.
    Proof.
      destruct a as [x|e],b as [y|f]; try discriminate.
      - intros [= Heq]. by apply boolean_inj in Heq as ->.
      - by intros [= ->].
    Qed.

    Variable model : lookup_model W O E.
    Definition checked x n : effect W bool E := λ w, presence model Attribute x n w Propagate.
    Definition read x n := chain (checked x n) (λ b, succeed (boolean b)).
    Definition positional (bad : list O -> W -> E -> W -> Prop) (raw : list O) :=
      match raw with [x;n] => read x n | _ => reject (bad raw) end.

    Lemma checked_result x n w r t :
      read x n w r t <-> ∃ status, checked x n w status t ∧ r = boxed status.
    Proof.
      split.
      - intros (status & mid & H & Hnext). exists status.
        destruct status; by destruct Hnext as [-> ->].
      - intros (status & H & ->). exists status,t. by destruct status.
    Qed.

    (* Distinct singletons let the caller recover the checked result.
       A handled miss returns False. A propagated error stays pending. *)
    Lemma checked_iff x n w status t :
      read x n w (boxed status) t <-> checked x n w status t.
    Proof.
      rewrite checked_result. split; last by exists status.
      intros (q & Hq & Heq). by apply boxed_inj in Heq as ->.
    Qed.

    Lemma read_at x n w status t :
      effect_at (checked x n) w status t -> effect_at (read x n) w (boxed status) t.
    Proof.
      intros H r u. rewrite checked_result. split.
      - intros (q & Hq & ->). by apply H in Hq as [-> ->].
      - intros [-> ->]. exists status. by rewrite H.
    Qed.

    (* All finalizer effects on a hit are visible in the returned
       world. No release occurs on a miss or a propagated error. *)
    Theorem outcome x n w r t :
      read x n w r t <->
      ∃ reply mid, optional_lookup model Attribute x n w reply mid ∧
        r = boxed (presence_result reply) ∧ after_result (discard_value model) reply mid t.
    Proof.
      rewrite checked_result. split.
      - intros (status & H & ->). apply checked_presence in H as (reply & mid & H & -> & Hdrop).
        by exists reply,mid.
      - intros (reply & mid & H & -> & Hdrop). exists (presence_result reply).
        split; last done. apply checked_presence. by exists reply,mid.
    Qed.

    Lemma checked_at x n w reply mid t :
      effect_at (optional_lookup model Attribute x n) w reply mid ->
      (∀ u, after_result (discard_value model) reply mid u <-> u = t) ->
      effect_at (checked x n) w (presence_result reply) t.
    Proof.
      intros Hget Hnext status u. unfold checked, presence. rewrite checked_presence.
      split.
      - intros (r & v & H & -> & Hafter). apply Hget in H as [-> ->]. by rewrite Hnext in Hafter.
      - intros [-> ->]. exists reply,mid. by rewrite Hget Hnext.
    Qed.
  End Presence.
End BuiltinPresence.
