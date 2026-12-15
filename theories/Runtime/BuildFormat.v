From Stdlib Require Import List ZArith Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text BuildValue.
Local Open Scope Z_scope.

(* CPython consumes these separators between units and at group ends.
   A compound unit such as O& still requires adjacent characters. *)
Definition separator (c : Z) := (c =? 32) || (c =? 9) || (c =? 44) || (c =? 58).
Fixpoint strip (s : text) : text :=
  match s with
  | [] => []
  | c :: rest => if separator c then strip rest else c :: strip rest
  end.

Lemma strip_app s t : strip (s ++ t) = strip s ++ strip t.
Proof. induction s as [|c s IH]; first done. simpl. by rewrite IH; destruct (separator c). Qed.

Definition unit_code (mode : ownership) : Z :=
  match mode with Retain => 79 | Transfer => 78 end.

Definition pattern (how : grouping) (modes : list ownership) : text :=
  let body := unit_code <$> modes in
  match how with Automatic => body | ExplicitTuple => 40 :: body ++ [41] end.

(* This normalization is specific to flat O, S and N formats. The
   canonical language contains no other argument type. *)
Definition rename (c : Z) := if c =? 83 then 79 else c.
Definition accepts how modes raw := rename <$> strip raw = pattern how modes.

Lemma canonical how modes : accepts how modes (pattern how modes).
Proof.
  have H : rename <$> strip (unit_code <$> modes) = unit_code <$> modes.
  { induction modes as [|x modes IH]; first done.
    destruct x.
    - exact (f_equal (cons 79) IH).
    - exact (f_equal (cons 78) IH). }
  destruct how; first done.
  change (40 :: (rename <$> strip ((unit_code <$> modes) ++ [41])) =
    40 :: (unit_code <$> modes) ++ [41]). by rewrite strip_app fmap_app H.
Qed.

Lemma code_injective (xs ys : list ownership) : unit_code <$> xs = unit_code <$> ys -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; try done.
  simpl. intros [= He Hs]. specialize (IH _ Hs). subst ys. by destruct x,y.
Qed.

Theorem unique h k xs ys raw :
  accepts h xs raw -> accepts k ys raw -> h = k /\ xs = ys.
Proof.
  unfold accepts. intros -> H. destruct h,k; split; try done.
  - exact (code_injective _ _ H).
  - destruct xs as [|[] xs]; done.
  - destruct xs as [|[] xs]; done.
  - destruct ys as [|[] ys]; done.
  - destruct ys as [|[] ys]; done.
  - simpl in H. injection H as H. apply code_injective. exact (app_inv_tail _ _ _ H).
Qed.

Example mixed : accepts ExplicitTuple [Retain;Transfer;Retain] [32;40;83;58;9;78;44;79;41;32].
Proof. done. Qed.

Example converter_is_not_an_object : ~ accepts Automatic [Retain] [79;38].
Proof. done. Qed.
