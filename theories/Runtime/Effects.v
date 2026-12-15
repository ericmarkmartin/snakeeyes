From SnakeEyes.Runtime Require Import Result.

Definition effect (W A E : Type) := W -> api_result A E -> W -> Prop.

Definition pending {A E} (out : api_result A E) : option E :=
  match out with Returned _ => None | Raised e => Some e end.

Definition succeed {W A E} (x : A) : effect W A E :=
  fun w out after => out = Returned x /\ after = w.

Definition reject {W A E} (raise : W -> E -> W -> Prop) : effect W A E :=
  fun w out after => exists e, out = Raised e /\ raise w e after.

(* The continuation runs only on success, in the world left by the
   first operation. On failure both the world and the exception pass
   straight through. *)
Definition chain {W A B E} (first : effect W A E)
    (next : A -> effect W B E) : effect W B E :=
  fun w out after => exists first_result mid, first w first_result mid /\
    match first_result with
    | Returned x => next x mid out after
    | Raised e => out = Raised e /\ after = mid
    end.

(* A temporary reference is consumed on either exit. Its finalizer can
   change the world while preserving the pending exception. *)
Definition cleanup {W A O E} (release : O -> option E -> W -> W -> Prop)
    (obj : O) (action : effect W A E) : effect W A E :=
  fun w out after => exists mid, action w out mid /\ release obj (pending out) mid after.

Section Laws.
  Context {W A B C E : Type}.
  Variable first : effect W A E.
  Variable next : A -> effect W B E.

  Lemma chain_returned w y after :
    chain first next w (Returned y) after <->
    exists x mid, first w (Returned x) mid /\ next x mid (Returned y) after.
  Proof.
    split.
    - intros [[x|e] [mid [H Hnext]]]; [eauto|destruct Hnext as [Hbad _]; discriminate].
    - intros [x [mid [H Hnext]]]. exists (Returned x), mid. auto.
  Qed.

  Lemma chain_raised w e after :
    chain first next w (Raised e) after <->
    first w (Raised e) after \/
    exists x mid, first w (Returned x) mid /\ next x mid (Raised e) after.
  Proof.
    split.
    - intros [[x|err] [mid [H Hnext]]]; [right; eauto|].
      destruct Hnext as [He ->]. injection He as ->. auto.
    - intros [H|[x [mid [H Hnext]]]].
      + exists (Raised e), after. auto.
      + exists (Returned x), mid. auto.
  Qed.

  Lemma chain_assoc (last : B -> effect W C E) w out after :
    chain (chain first next) last w out after <->
    chain first (fun x => chain (next x) last) w out after.
  Proof.
    split.
    - intros [b [m [[a [k [Hfirst Hnext]]] Hlast]]].
      exists a, k. split; [assumption|]. destruct a as [x|e].
      + exists b, m. auto.
      + destruct Hnext as [-> ->]. exact Hlast.
    - intros [[x|e] [k [Hfirst Hrest]]].
      + destruct Hrest as [b [m [Hnext Hlast]]].
        exists b, m. split; [exists (Returned x), k; auto|assumption].
      + exists (Raised e), k. split; [exists (Raised e), k; auto|assumption].
  Qed.
End Laws.
