From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import AfterSuppression SuppressionResult.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge ManagerBounds.

Local Open Scope nat_scope.

Section Suppression.
  Context {W A E : Type}.
  Local Notation answer := (api_result (completion A) E).
  Local Notation V := (W * state)%type.
  Variable syms : symbols.
  Variable left right : effect V (completion A) E.
  Local Notation trace := (suppression_trace left right).

  Definition suppression_tail (first : answer) (v : V) (r : bool * answer) (u : V) :=
    match first with
    | Returned Suppressed => r.1 = true ∧ right v r.2 u
    | _ => r = (false,first) ∧ u = v
    end.

  Lemma suppressed_continuation v r u :
    trace v r u <-> then_history left suppression_tail v r u.
  Proof.
    destruct r as [[] out]; unfold suppression_trace,then_history; cbn [fst snd]; split.
    - intros (mid & H1 & H2). by exists (Returned Suppressed),mid.
    - intros ([[a|]|e] & mid & H1 & Hmore); try by destruct Hmore as [H _]; discriminate.
      exists mid. exact (conj H1 (proj2 Hmore)).
    - intros [Hneq H1]. exists out,u. split; first done. by destruct out as [[a|]|e].
    - intros ([[a|]|e] & mid & H1 & Hmore); destruct Hmore as [Hr Hu]; try discriminate;
        inversion Hr; subst; (split; [discriminate|done]).
  Qed.

  Lemma tail_runs mid k second next :
    history syms right mid k second next ->
    history syms (suppression_tail (Returned Suppressed)) mid k (true,second) next.
  Proof.
    intros H σ Hlink. destruct (H _ Hlink) as [Hall Hexists]. split.
    - intros [more out] u τ [He Hrun]. cbn [fst snd] in He,Hrun. subst more.
      destruct (Hall _ _ _ Hrun) as [-> ?]. done.
    - intros Hspace. destruct (Hexists Hspace) as (τ & Hrun & Hp). by exists τ.
  Qed.

  (* The second block only contributes to the space bound when
     control can reach it. The native state at that point includes
     any allocation history left by the first block. *)
  Theorem history_suppression w n first mid k second next :
    history syms left w n first mid ->
    (first = Returned Suppressed -> history syms right mid k second next) ->
    let r := blocks_result first second in
    history syms trace w (Nat.max n (if r.1 then k else 0)) r (if r.1 then next else mid).
  Proof.
    intros Hleft Hright r.
    apply (history_redirect _ _ (then_history left suppression_tail) _ w).
    - intros σ. apply suppressed_continuation.
    - apply (history_compose _ _ _ _ _ _ _ _ _ _ Hleft).
      destruct first as [[a|]|e].
      + by apply history_local.
      + by apply tail_runs; apply Hright.
      + by apply history_local.
  Qed.
End Suppression.
