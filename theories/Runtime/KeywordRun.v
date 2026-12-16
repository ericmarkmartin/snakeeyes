From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text EffectProgram ParseArgs KeywordCode KeywordFlow.

(* A runnable specialization. The fetched value has its own world,
   including on a miss or an exception. *)
Record machine (W O E : Type) := Machine {
  fetch : text -> program W (option O) E;
  publish : O -> W -> W;
  drop : O -> W -> W;
  abort : diagnostic -> W -> E * W
}.
Arguments Machine {W O E} _ _ _ _.
Arguments fetch {W O E} _.
Arguments publish {W O E} _.
Arguments drop {W O E} _.
Arguments abort {W O E} _.

Section Execute.
  Context {W O E : Type}.
  Variable m : machine W O E.
  Definition as_operations := Operations
    (λ key, related (fetch m key)) (publish m)
    (λ x w final, final = drop m x w) (λ why, reported (abort m why)).

  Local Notation result := (record W O E * W)%type.
  Definition write (value : option (W * O)) (r : result) : result :=
    (prepend value r.1, r.2).

  Definition owned keep x (next : W -> result) w : result :=
    let tail := next (drop m x (ready as_operations keep x w)) in
    (updated keep x w tail.1,tail.2).

  Fixpoint execute (task : code O) : W -> result :=
    match task with
    | Done => λ w, (accepted [],w)
    | Error why => λ w, (rejected (abort m why w).1,(abort m why w).2)
    | Skip next => λ w, write None (execute next w)
    | Positional x next => owned true x (execute next)
    | Lookup key keep miss hit => λ w,
        match fetch m key w with
        | (Raised e,mid) => (rejected e,mid)
        | (Returned None,mid) => execute miss mid
        | (Returned (Some x),mid) => owned keep x (execute hit) mid
        end
    end.

  Definition agrees (step : W -> record W O E -> W -> Prop) (f : W -> result) :=
    forall w out after, step w out after <-> out = (f w).1 /\ after = (f w).2.

  Lemma owned_exact keep x step f :
    agrees step f -> agrees (temporary as_operations keep x step) (owned keep x f).
  Proof.
    intros IH w out after. rewrite /temporary /owned. split.
    - intros (fresh & tail & -> & H & ->). by apply IH in H as [-> ->].
    - intros [-> ->]. eexists _, _. split; first done.
      split; [apply IH|]; done.
  Qed.

  Theorem run_iff task : agrees (run as_operations task) (execute task).
  Proof.
    induction task as [|why|x rest IH|rest IH|key keep miss Hmiss hit Hhit]; first done.
    - intros w out after. cbn [run execute]. split.
      + intros (e & -> & -> & ->). done.
      + intros [-> ->]. by exists (abort m why w).1.
    - apply owned_exact, IH.
    - intros w out after. cbn [run execute]. split.
      + intros (tail & H & ->). by apply IH in H as [-> ->].
      + intros [-> ->]. exists (execute rest w).1. split; [apply IH|]; done.
    - intros w out after. cbn [run execute as_operations lookup_key related].
      split.
      + intros (answer & mid & [-> ->] & H).
        destruct (fetch m key w) as [[[x|]|e] fresh]; last done.
        * by apply (owned_exact keep x _ _ Hhit fresh).
        * by apply Hmiss.
      + intros H. eexists _, _. split; [split; reflexivity|].
        destruct (fetch m key w) as [[[x|]|e] fresh]; last done.
        * by apply (owned_exact keep x _ _ Hhit fresh).
        * by apply Hmiss.
  Qed.

  Theorem run_execute task w :
    run as_operations task w (execute task w).1 (execute task w).2.
  Proof. by apply run_iff. Qed.
End Execute.
