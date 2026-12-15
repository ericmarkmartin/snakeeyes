From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text BuildPlan.
Local Open Scope Z_scope.

(* The canonical grammar has no separators. Each ordinary byte consumes
   one argument and an optional # or & consumes a second one. The caller
   establishes which spellings and argument types are legal. *)
Inductive symbol :=
  | Open (b : bracket) | Close (b : bracket) | Start | Extra.

Definition classify (c : Z) :=
  match c with
  | 40 => Open TupleGroup | 41 => Close TupleGroup
  | 91 => Open ListGroup | 93 => Close ListGroup
  | 123 => Open DictGroup | 125 => Close DictGroup
  | 35 | 38 => Extra
  | _ => Start
  end.

Definition boundary (s : text) :=
  match s with [] => True | c :: _ => classify c ≠ Extra end.

Section Reader.
  Context {D : Type}.
  Local Notation token := (text * list D)%type.
  Local Notation tree := (plan token).

  (* Arguments are consumed from the front. On the way back each closing
     delimiter saves the following siblings until its opener is reached. *)
  Inductive stack :=
    | Invalid
    | State (current : tree) (saved : list (bracket * tree)).

  Definition save b s :=
    match s with
    | Invalid => Invalid
    | State p stk => State EndPlan ((b,p)::stk)
    end.

  Definition close b s :=
    match s with
    | State p ((k,q)::stk) =>
        match b, k with
        | TupleGroup, TupleGroup | ListGroup, ListGroup | DictGroup, DictGroup =>
            State (Block b p q) stk
        | _, _ => Invalid
        end
    | _ => Invalid
    end.

  Definition put t s :=
    match s with
    | Invalid => Invalid
    | State p stk => State (Arg t p) stk
    end.

  Fixpoint scan (s : text) (ds : list D) {struct s} : stack :=
    match s with
    | [] => match ds with [] => State EndPlan [] | _ => Invalid end
    | c :: rest =>
        match classify c with
        | Open b => close b (scan rest ds)
        | Close b => save b (scan rest ds)
        | Extra => Invalid
        | Start =>
            match ds with
            | [] => Invalid
            | d :: more =>
                match rest with
                | [] => put ([c],[d]) (scan rest more)
                | x :: tail =>
                    match classify x with
                    | Extra =>
                        match more with
                        | [] => Invalid
                        | e :: last => put ([c;x],[d;e]) (scan tail last)
                        end
                    | _ => put ([c],[d]) (scan rest more)
                    end
                end
            end
        end
    end.

  Definition decode s ds :=
    match scan s ds with
    | State p [] => Some p
    | _ => None
    end.

  Inductive shape : text -> list D -> Prop :=
    | single c d : classify c = Start -> shape [c] [d]
    | double c x d e : classify c = Start -> classify x = Extra -> shape [c;x] [d;e].

  Lemma scan_unit s ds t xs :
    shape t xs -> boundary s -> scan (t ++ s) (xs ++ ds) = put (t,xs) (scan s ds).
  Proof.
    intros H Hb. destruct H as [c d Hc | c x d e Hc Hx].
    - rewrite /= Hc. destruct s as [|x s]; first done.
      simpl in Hb. destruct (classify x); done.
    - by rewrite /= Hc Hx.
  Qed.

  Fixpoint join (p q : tree) : tree :=
    match p with
    | EndPlan => q
    | Arg x more => Arg x (join more q)
    | Block b inside more => Block b inside (join more q)
    end.

  Lemma join_empty p : join p EndPlan = p.
  Proof. induction p; simpl; congruence. Qed.

  Definition prefix p s :=
    match s with Invalid => Invalid | State q stk => State (join p q) stk end.

  Definition opener b := match b with TupleGroup => 40 | ListGroup => 91 | DictGroup => 123 end.
  Definition closer b := match b with TupleGroup => 41 | ListGroup => 93 | DictGroup => 125 end.

  Lemma scan_open b s ds :
    scan (opener b :: s) ds = close b (scan s ds).
  Proof. by destruct b. Qed.
  Lemma scan_close b s ds :
    scan (closer b :: s) ds = save b (scan s ds).
  Proof. by destruct b. Qed.

  Context {A : Type}.
  Variable spell : A -> text.
  Variable args : A -> list D.
  Hypothesis legal : forall a, shape (spell a) (args a).
  Definition project a := (spell a,args a).

  Lemma start_plan p s : boundary s -> boundary (render spell p ++ s).
  Proof.
    intros Hb. destruct p as [|a p|b inside p]; first done.
    - simpl. destruct (legal a); simpl; congruence.
    - by destruct b.
  Qed.

  Lemma scan_plan p s ds :
    boundary s ->
    scan (render spell p ++ s) (flat_map args (leaves p) ++ ds) =
      prefix (transform project p) (scan s ds).
  Proof.
    revert s ds. induction p as [|a more IH|b inside HI more IH]; intros s ds Hb.
    - simpl. by destruct (scan s ds).
    - simpl. rewrite -!app_assoc (scan_unit _ _ _ _ (legal a) (start_plan more s Hb)).
      rewrite IH //. by destruct (scan s ds).
    - have Hwrap : forall t, wrap b t = opener b :: t ++ [closer b] by destruct b.
      simpl. rewrite Hwrap flat_map_app -!app_assoc. cbn [app]. rewrite -app_assoc. cbn [app].
      have Hc : boundary (closer b :: render spell more ++ s) by destruct b.
      rewrite scan_open (HI _ _ Hc).
      rewrite scan_close IH //.
      destruct (scan s ds) as [|q stk]; first done.
      rewrite /save /prefix join_empty. by destruct b.
  Qed.

  Theorem decode_plan p :
    decode (render spell p) (flat_map args (leaves p)) = Some (transform project p).
  Proof.
    have H := scan_plan p [] [] I. rewrite !app_nil_r /= /prefix join_empty in H.
    by rewrite /decode H.
  Qed.
End Reader.
