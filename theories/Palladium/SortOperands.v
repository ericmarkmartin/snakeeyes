From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine FrameControl OperandSort.

Lemma sorts_rev {Id} (xs : list (datum Id)) :
  sort_of <$> rev xs = rev (sort_of <$> xs).
Proof. induction xs; first done. cbn [rev fmap list_fmap]. by rewrite fmap_app IHxs. Qed.

Lemma reference_operands {Id} (args : list (datum Id)) n :
  sort_of <$> args = replicate n RefSort ->
  ∃ xs, args = ObjectValue <$> xs ∧ length xs = n.
Proof.
  induction args as [|v args IH] in n |- *.
  - destruct n; last done. by exists [].
  - destruct n as [|n]; first done. destruct v as [x|z]; last done.
    intros [= H]. destruct (IH n H) as [xs [-> <-]]. by exists (x::xs).
Qed.

(* Recover the exact boundary between this operation's operands and
   the earlier temporaries. Every explicit operand was supplied, even
   when several of their values happen to be identical. *)
Lemma operand_boundary {Id} (stack : list (datum Id)) op :
  rev (take (arity op) (sort_of <$> stack)) = expects op ->
  ∃ args rest, stack = rev args ++ rest ∧ length args = arity op ∧
    sort_of <$> args = expects op.
Proof.
  intros H. exists (rev (take (arity op) stack)), (drop (arity op) stack).
  split; first by rewrite rev_involutive take_drop.
  rewrite -fmap_take -sorts_rev in H. split; last done.
  by rewrite -(length_fmap sort_of) H expects_arity.
Qed.

Definition operand_shape {Id} op (stack : list (datum Id)) : Prop :=
  match op with
  | ResolveGlobal | MeasureLength => ∃ x rest, stack = ObjectValue x :: rest
  | LookupAttribute => ∃ x y rest, stack = ObjectValue y :: ObjectValue x :: rest
  | InvokeObject n => ∃ f xs rest, n = length xs ∧ stack = request_operands f xs rest
  | MakeInteger => ∃ z rest, stack = ScalarValue z :: rest
  | _ => True
  end.

Lemma operand_shape_valid {Id} (stack : list (datum Id)) op :
  rev (take (arity op) (sort_of <$> stack)) = expects op -> operand_shape op stack.
Proof.
  intros H. destruct (operand_boundary _ _ H) as (args & rest & -> & Hlen & Hargs).
  destruct op as [| | | | |n| | |]; try done.
  - destruct args as [|[x|z] [|y ys]]; try done. by exists x, rest.
  - destruct args as [|[x|a] [|[y|b] [|z zs]]]; try done. by exists x, y, rest.
  - destruct (reference_operands args (S n) Hargs) as [[|f xs] [-> Hxs]]; first done.
    exists f, xs, rest. split; [by injection Hxs|done].
  - destruct args as [|[x|z] [|y ys]]; try done. by exists x, rest.
  - destruct args as [|[x|z] [|y ys]]; try done. by exists z, rest.
Qed.

(* In a closed frame an input may itself be a scalar. The produced
   sort is taken from the corresponding input, without a cast. *)
Definition index_valid {Id} (table : pools Id) (inputs : list (datum Id)) op : Prop :=
  match op with
  | ReadLocal i => ∃ v, inputs !! i = Some v
  | LoadConstant i => ∃ x, constants table !! i = Some x
  | LoadNameLiteral i => ∃ x, name_ids (name_literals table) !! i = Some x
  | _ => True
  end.

Theorem checked_operands {Id} table (inputs stack : list (datum Id)) op next :
  inspect_op (runtime_layout table inputs) op (sort_of <$> stack) = Some next ->
  index_valid table inputs op ∧ operand_shape op stack.
Proof.
  intros H. apply inspected in H as [Hshape (s & Hout & _)].
  split; last by apply operand_shape_valid.
  destruct op as [i|i|i| | | | | |]; try done.
  - cbn [produces runtime_layout input_sorts] in Hout.
    rewrite list_lookup_fmap in Hout. apply fmap_Some in Hout as (v & Hi & _). by exists v.
  - cbn [produces runtime_layout constant_slots] in Hout.
    destruct (Nat.ltb i (length (constants table))) eqn:Hlt; last done.
    apply lookup_lt_is_Some_2. by apply Nat.ltb_lt.
  - cbn [produces runtime_layout name_slots] in Hout.
    destruct (Nat.ltb i (length (name_literals table))) eqn:Hlt; last done.
    apply lookup_lt_is_Some_2. rewrite /name_ids length_fmap. by apply Nat.ltb_lt.
Qed.
