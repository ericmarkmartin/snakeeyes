From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame Block Normalize.

(* The generated block is straight-line code. Every argument, callee,
   attribute operand or scalar operand is a local read of an earlier
   result, and every assignment introduces the next unused index. *)
Definition previous {Name} n (e : Expr.expression (temporary Name)) :=
  ∃ i, e = read_slot i ∧ i < n.

Definition flat {Name} n (e : Expr.expression (temporary Name)) :=
  match e with
  | Expr.Local (inr i) => i < n
  | Expr.GetAttr x k => previous n x ∧ previous n k
  | Expr.Call f args => previous n f ∧ Forall (previous n) args
  | Expr.RawLength x | Expr.BoxInteger x => previous n x
  | _ => True
  end.

Fixpoint ordered {Name} n (bs : bindings (temporary Name)) m : Prop :=
  match bs with
  | [] => n = m
  | (x,e) :: rest => x = inr n ∧ flat n e ∧ ordered (S n) rest m
  end.

Section Order.
  Context {Name : Type}.
  Implicit Types (bs : bindings (temporary Name)).

  Lemma ordered_slots n bs m :
    ordered n bs m -> m = n + length bs ∧ bs.*1 = inr <$> seq n (length bs).
  Proof.
    induction bs as [|[x rhs] bs IH] in n |- *.
    - cbn [ordered length]. intros ->. split; [lia|done].
    - intros [-> [_ H]]. destruct (IH _ H) as [Hm Hnames].
      cbn [length seq]. split; first lia. by rewrite !fmap_cons Hnames.
  Qed.

  Lemma ordered_append n bs m rest k :
    ordered n bs m -> ordered m rest k -> ordered n (bs ++ rest) k.
  Proof.
    induction bs as [|[x rhs] bs IH] in n |- *.
    - cbn [ordered]. by intros ->.
    - intros [-> [Hrhs Hbs]] Hrest. split; first done. split; first done. by apply IH.
  Qed.

  Lemma previous_read n i : i < n -> previous (Name:=Name) n (read_slot i).
  Proof. by exists i. Qed.

  Definition shaped {A} (p : plan Name A) (P : nat -> A -> Prop) n :=
    ordered n (statements (p n)) (unused (p n)) ∧ P (unused (p n)) (result_slot (p n)).

  Lemma shaped_splice {A B} (p : plan Name A) (q : A -> plan Name B) P Q n :
    shaped p P n ->
    (P (unused (p n)) (result_slot (p n)) ->
      shaped (q (result_slot (p n))) Q (unused (p n))) ->
    shaped (splice p q) Q n.
  Proof.
    intros [Hp Hv] Hnext. destruct (Hnext Hv) as [Hq Hout].
    split; last done. by eapply ordered_append.
  Qed.

  Local Notation earlier := (λ (n i : nat), i < n).
  Lemma shaped_assign n rhs : flat (Name:=Name) n rhs -> shaped (assign rhs) earlier n.
  Proof. intros H. split; [by repeat split|cbn [assign unused result_slot]; lia]. Qed.

  Lemma shaped_schedule (args : list (Expr.expression Name)) :
    Forall (λ e, ∀ n, shaped (normalize e) earlier n) args ->
    ∀ n, shaped (schedule normalize args) (λ m, Forall (earlier m)) n.
  Proof.
    induction 1 as [|a args Ha _ IH]; intros n.
    - split; [done|constructor].
    - cbn [schedule]. eapply shaped_splice; first apply Ha.
      intros Hi. eapply shaped_splice; first apply IH. intros Hs.
      split; first done. constructor; last done.
      cbn [existing unused result_slot].
      destruct (IH (unused (normalize a n))) as [Hord _].
      apply ordered_slots in Hord. cbv beta in Hi. lia.
  Qed.

  Theorem normalized_order (e : Expr.expression Name) n :
    shaped (normalize e) earlier n.
  Proof.
    revert n. induction e as [name|i|i|i|x k IHx IHk|f args IHf IHargs|z|x IH|x IH]
      using Expr.expression_induction; intros n; cbn [normalize]; try by apply shaped_assign.
    - eapply shaped_splice; first apply IHx. intros Hx.
      eapply shaped_splice; first apply IHk. intros Hk. apply shaped_assign.
      split; apply previous_read; last done.
      destruct (IHk (unused (normalize x n))) as [Hord _].
      apply ordered_slots in Hord. cbv beta in Hx. lia.
    - eapply shaped_splice; first apply IHf. intros Hf.
      eapply shaped_splice; first apply shaped_schedule, IHargs. intros Hargs.
      apply shaped_assign. split.
      + apply previous_read.
        destruct (shaped_schedule args IHargs (unused (normalize f n))) as [Hord _].
        apply ordered_slots in Hord. cbv beta in Hf. lia.
      + rewrite Forall_fmap. induction Hargs; constructor; [by apply previous_read|done].
    - eapply shaped_splice; first apply IH. intros Hi. by apply shaped_assign, previous_read.
    - eapply shaped_splice; first apply IH. intros Hi. by apply shaped_assign, previous_read.
  Qed.
End Order.

Theorem normalized_shape {Name Id} (body : expression_body Name Id) :
  let b := normalize_body body in
  let bs := initializers b in
  bs.*1 = inr <$> seq 0 (length bs) ∧
  ordered 0 bs (length bs) ∧
  ∃ i, i < length bs ∧ body_statement (returning b) = Expr.Return (read_slot i).
Proof.
  unfold normalize_body. destruct (body_statement body) as [e].
  destruct (normalized_order e 0) as [Hord Hi].
  destruct (ordered_slots _ _ _ Hord) as [Hlen Hnames].
  split; first done. cbn [initializers returning body_statement].
  cbn [Nat.add] in Hlen. rewrite -Hlen. split; first done. eauto.
Qed.
