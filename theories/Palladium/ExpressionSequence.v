From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval.

Section Evaluation.
  Context {W A B Id : Type}.
  Implicit Types (p q : effect W A Id) (next : A -> effect W B Id)
    (k : A -> W -> Prop) (fail : Id -> W -> Prop) (mode : observation).

  Lemma observe_same mode p q w k fail :
    (forall r after, p w r after <-> q w r after) ->
    observe_effect mode p w k fail <-> observe_effect mode q w k fail.
  Proof.
    intros Heq. destruct mode; split.
    - intros (r & next & Hp & Hpost). exists r, next. by rewrite -Heq.
    - intros (r & next & Hq & Hpost). exists r, next. by rewrite Heq.
    - intros [(r & next & Hp) Hpost]. split.
      + exists r, next. by apply Heq.
      + intros out after Hq. apply Hpost. by apply Heq.
    - intros [(r & next & Hq) Hpost]. split.
      + exists r, next. by apply Heq.
      + intros out after Hp. apply Hpost. by apply Heq.
  Qed.

  Lemma observe_reachable mode p w k k' fail :
    (forall x after, p w (Returned x) after -> (k x after <-> k' x after)) ->
    observe_effect mode p w k fail <-> observe_effect mode p w k' fail.
  Proof.
    intros Hk. have Hpost r after : p w r after ->
        (dispatch_exit k fail r after <-> dispatch_exit k' fail r after).
    { destruct r; [apply Hk|done]. }
    destruct mode; split.
    - intros (r & after & Hr & H). exists r, after. by rewrite -(Hpost _ _ Hr).
    - intros (r & after & Hr & H). exists r, after. by rewrite (Hpost _ _ Hr).
    - intros [Hen H]. split; first done. intros r after Hr. by apply Hpost, H.
    - intros [Hen H]. split; first done. intros r after Hr. by apply Hpost, H.
  Qed.

  Lemma observe_impossible mode w k fail :
    observe_effect mode impossible_effect w k fail <-> False.
  Proof.
    split; last done. destruct mode; [by intros (? & ? & [] & _)|by intros [(? & ? & []) _]].
  Qed.

  (* A relation for a whole call hides intermediate states. Expanding
     it into two instructions requires progress at every reachable
     successful intermediate state when proving universal safety. *)
  Lemma observe_chain mode p next w post fail :
    (mode = Required -> forall x mid, p w (Returned x) mid ->
      exists out after, next x mid out after) ->
    observe_effect mode (chain p next) w post fail <->
      observe_effect mode p w (λ x mid, observe_effect mode (next x) mid post fail) fail.
  Proof.
    intros Hready. destruct mode.
    - split.
      + intros (r & after & ([x|e] & mid & Hfirst & Hnext) & Hpost).
        * exists (Returned x), mid. split; first done. by exists r, after.
        * destruct Hnext as [-> ->]. by exists (Raised e), mid.
      + intros ([x|e] & mid & Hfirst & Hstep).
        * destruct Hstep as (r & after & Hnext & Hpost).
          exists r, after. split; last done. by exists (Returned x), mid.
        * exists (Raised e), mid. split; last done. by exists (Raised e), mid.
    - split.
      + intros [(r & after & first & mid & Hp & Hnext) Hpost].
        split; first by exists first, mid. intros [x|e] m Hfirst.
        * split; first by apply Hready. intros out final Hsecond.
          apply Hpost. by exists (Returned x), m.
        * apply (Hpost (Raised e)). by exists (Raised e), m.
      + intros [(first & mid & Hp) Hpost]. split.
        * destruct first as [x|e].
          -- destruct (Hpost _ _ Hp) as [(r & after & Hnext) _].
             exists r, after. by exists (Returned x), mid.
          -- exists (Raised e), mid. by exists (Raised e), mid.
        * intros r after ([y|err] & m & Hfirst & Hnext).
          -- exact ((proj2 (Hpost _ _ Hfirst)) _ _ Hnext).
          -- destruct Hnext as [-> ->]. exact (Hpost _ _ Hfirst).
  Qed.
End Evaluation.
