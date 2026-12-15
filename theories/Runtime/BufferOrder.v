From Stdlib Require Import List ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import BufferLayout.
Import ListNotations.
Local Open Scope Z_scope.

(* Each coordinate denotes one complete item. The last axis varies
   fastest in C order. Fortran order reverses the axis order twice. *)
Fixpoint coordinates (axes : list Z) : list (list Z) :=
  match axes with
  | [] => [[]]
  | n :: rest =>
    flat_map (fun i => map (cons (Z.of_nat i)) (coordinates rest)) (seq 0 (Z.to_nat n))
  end.

Definition ordered order axes :=
  if order =? f_order then map (@rev Z) (coordinates (rev axes)) else coordinates axes.

Lemma flat_items_length (rest : list (list Z)) indices :
  length (flat_map (fun i => map (cons (Z.of_nat i)) rest) indices) =
  (length indices * length rest)%nat.
Proof. induction indices; [reflexivity|]. simpl. rewrite length_app length_map IHindices. reflexivity. Qed.

Lemma coordinates_length axes :
  Forall (fun n => 0 <= n) axes -> Z.of_nat (length (coordinates axes)) = count axes.
Proof.
  intros Haxes. induction Haxes as [|n tail Hn _ IH]; first reflexivity.
  simpl. rewrite flat_items_length length_seq Nat2Z.inj_mul (Z2Nat.id n Hn) IH; auto.
Qed.

Lemma count_append axes rest :
  count (axes ++ rest) = count axes * count rest.
Proof.
  unfold count. induction axes; cbn [app fold_right]; [ring|]. rewrite IHaxes. ring.
Qed.

Lemma count_reverse axes : count (rev axes) = count axes.
Proof.
  induction axes; first reflexivity. simpl. rewrite count_append IHaxes.
  unfold count. cbn [fold_right]. ring.
Qed.

Lemma ordered_length order axes :
  Forall (fun n => 0 <= n) axes -> Z.of_nat (length (ordered order axes)) = count axes.
Proof.
  intros H. unfold ordered. destruct (order =? f_order); last by apply coordinates_length.
  rewrite length_map (coordinates_length _ (Forall_rev H)). apply count_reverse.
Qed.

Definition bounded := Forall2 (fun i n : Z => 0 <= i < n).

Lemma coordinates_bounded axes coord : In coord (coordinates axes) -> bounded coord axes.
Proof.
  revert coord. induction axes as [|n rest IH]; intros coord Hin.
  - destruct Hin as [<-|[]]. constructor.
  - apply in_flat_map in Hin. destruct Hin as (i & Hi & Hin). apply in_seq in Hi.
    apply in_map_iff in Hin. destruct Hin as (xs & <- & Hxs).
    constructor; [lia|by apply IH].
Qed.

Lemma bounded_reverse xs axes : bounded xs axes -> bounded (rev xs) (rev axes).
Proof.
  intros H. induction H as [|x n tail rest Hx _ IH]; first constructor.
  simpl. apply Forall2_app; [assumption|constructor; [assumption|constructor]].
Qed.

Lemma ordered_bounded order axes coord : In coord (ordered order axes) -> bounded coord axes.
Proof.
  unfold ordered. destruct (order =? f_order); last apply coordinates_bounded.
  intros H. apply in_map_iff in H. destruct H as (xs & <- & Hxs).
  rewrite -(rev_involutive axes). apply bounded_reverse, coordinates_bounded. assumption.
Qed.

(* For an already contiguous input 'A' chooses the physical order. On
   a slow path CPython builds a C-order target unless 'F' is explicit. *)
Definition copy_order order g :=
  if (order =? f_order) || ((order =? any_order) && negb (contiguous c_order g)
                             && contiguous f_order g) then f_order else c_order.

Definition expanded (g : geometry) :=
  match shape g, strides g with
  | Some axes, None => packed c_order (item_bytes g) axes
  | _, _ => g
  end.

Definition item_paths order g :=
  map (moves (expanded g)) (ordered (copy_order order g) (option_list (shape g))).

Definition advance_first {A} (xs : list A) :=
  match xs with [] => [] | x :: rest => rest ++ [x] end.

Lemma advanced_length {A} (xs : list A) : length (advance_first xs) = length xs.
Proof. destruct xs; first reflexivity. simpl. rewrite length_app. simpl. lia. Qed.

Lemma advanced_member {A} (xs : list A) x : In x (advance_first xs) <-> In x xs.
Proof. destruct xs; first reflexivity. simpl. rewrite in_app_iff. simpl. tauto. Qed.

Lemma copy_coordinates g axes order :
  valid_geometry g -> shape g = Some axes ->
  Z.of_nat (length (item_paths order g)) * item_bytes g = byte_count g.
Proof.
  intros [_ [_ H]] Hshape. rewrite Hshape in H.
  destruct H as (_ & _ & Haxes & Hbytes & _).
  unfold item_paths. rewrite length_map Hshape. simpl.
  rewrite (ordered_length _ _ Haxes) Hbytes. ring.
Qed.

Lemma coordinates_complete axes ix : bounded ix axes -> In ix (coordinates axes).
Proof.
  intros H. induction H as [|i n xs rest Hi _ IH]; first by left.
  apply in_flat_map. exists (Z.to_nat i). split.
  - apply in_seq. lia.
  - rewrite (Z2Nat.id i ltac:(lia)). by apply in_map.
Qed.

Lemma ordered_exact order axes ix : In ix (ordered order axes) <-> bounded ix axes.
Proof.
  split; first apply ordered_bounded. intros H.
  unfold ordered. destruct (order =? f_order); last by apply coordinates_complete.
  apply in_map_iff. exists (rev ix). split; first apply rev_involutive.
  by apply coordinates_complete, bounded_reverse.
Qed.

Local Lemma injective_map {A B} (f : A -> B) xs :
  (forall x y, f x = f y -> x = y) -> NoDup xs -> NoDup (map f xs).
Proof.
  intros Hinj H. induction H as [|x tail Hx _ IH]; first constructor.
  simpl. constructor; last done. intros Hin.
  apply in_map_iff in Hin. destruct Hin as [y [He Hy]].
  apply Hinj in He. by subst y.
Qed.

Lemma coordinates_once axes : NoDup (coordinates axes).
Proof.
  induction axes as [|n rest IH].
  - simpl. constructor; [done|constructor].
  - simpl. have Hseq := seq_NoDup (Z.to_nat n) 0.
    generalize (seq 0 (Z.to_nat n)) Hseq. intros indices Hids.
    induction Hids as [|i tail Hfresh _ IHtail]; first constructor.
    simpl. apply NoDup_app; [apply injective_map; [congruence|done]|done|].
    intros xs Hx Hin. apply in_map_iff in Hx. destruct Hx as (x & <- & _).
    apply in_flat_map in Hin. destruct Hin as (j & Hj & H).
    apply in_map_iff in H. destruct H as (? & [= He _] & _).
    apply Nat2Z.inj in He. by subst j.
Qed.

Lemma ordered_once order axes : NoDup (ordered order axes).
Proof.
  unfold ordered. destruct (order =? f_order); last apply coordinates_once.
  apply injective_map; last apply coordinates_once.
  intros x y Heq. by rewrite -(rev_involutive x) Heq rev_involutive.
Qed.

Lemma advanced_once axes : NoDup (advance_first (coordinates axes)).
Proof.
  have H := coordinates_once axes. destruct (coordinates axes) as [|x xs]; first constructor.
  inversion H as [|? ? Hnotin Hxs]; subst. simpl. apply NoDup_app; first done.
  - constructor; [done|constructor].
  - intros y Hy [He|[]]. by subst.
Qed.

Example row_order : ordered c_order [2;3] = [[0;0];[0;1];[0;2];[1;0];[1;1];[1;2]].
Proof. reflexivity. Qed.

Example column_order : ordered f_order [2;3] = [[0;0];[1;0];[0;1];[1;1];[0;2];[1;2]].
Proof. reflexivity. Qed.

Example copydata_order :
  advance_first (coordinates [2;2]) = [[0;1];[1;0];[1;1];[0;0]].
Proof. reflexivity. Qed.
