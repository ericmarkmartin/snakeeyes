From Stdlib Require Import List Bool ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.

(* These sizes count bytes. None is a missing array, distinct from an
   empty supplied array. A scalar has no axes and occupies one item. *)
Record geometry := Geometry {
  byte_count : Z;
  item_bytes : Z;
  dimensions : nat;
  shape : option (list Z);
  strides : option (list Z);
  suboffsets : option (list Z)
}.

Definition c_order := 67.
Definition f_order := 70.
Definition any_order := 65.

Definition count (axes : list Z) := fold_right Z.mul 1 axes.

Definition valid_geometry g :=
  0 <= byte_count g /\ 0 < item_bytes g /\
  match shape g with
  | None => strides g = None /\ suboffsets g = None /\
      ((dimensions g = 0%nat /\ byte_count g = item_bytes g) \/ dimensions g = 1%nat)
  | Some axes =>
      length axes = dimensions g /\ dimensions g <> 0%nat /\ Forall (fun x => 0 <= x) axes /\
      byte_count g = item_bytes g * count axes /\
      match strides g with
      | None => suboffsets g = None
      | Some steps => length steps = dimensions g /\
          match suboffsets g with None => True | Some sub => length sub = dimensions g end
      end
  end.

Fixpoint forward (width : Z) (axes : list Z) : list Z :=
  match axes with
  | [] => []
  | n :: rest => width :: forward (width*n) rest
  end.

Definition fastest order (axes : list Z) :=
  if order =? f_order then axes else rev axes.

Definition fill order width axes := fastest order (forward width (fastest order axes)).

(* Bound every signed multiplication, including the final one. Merely
   bounding the product is insufficient when a later dimension is zero. *)
Fixpoint safe_products limit width (axes : list Z) : Prop :=
  0 <= width <= limit /\
  match axes with
  | [] => True
  | n :: rest => 0 <= n /\ safe_products limit (width*n) rest
  end.

Definition fill_allowed limit order width axes :=
  0 < width /\ safe_products limit width (fastest order axes).

Fixpoint check_steps width (axes steps : list Z) : bool :=
  match axes, steps with
  | [], [] => true
  | n :: more, s :: rest =>
      ((n <=? 1) || (s =? width)) && check_steps (width*n) more rest
  | _, _ => false
  end.

Definition option_list (xs : option (list Z)) := match xs with Some l => l | None => [] end.
Definition supplied (xs : option (list Z)) := exists l, xs = Some l.

Definition effective_axes axes := length (filter (fun n => 1 <? n) axes).

Definition in_order order g :=
  if byte_count g =? 0 then true else
  match strides g with
  | None => if order =? f_order then
              (Nat.leb (dimensions g) 1 || Nat.leb (effective_axes (option_list (shape g))) 1)%bool
            else true
  | Some steps => check_steps (item_bytes g) (fastest order (option_list (shape g)))
                                             (fastest order steps)
  end.

(* A non-null suboffset array always wins, even for a zero-length view
   or an array containing only negative entries. *)
Definition contiguous order g :=
  match suboffsets g with
  | Some _ => false
  | None =>
      if order =? c_order then in_order c_order g else
      if order =? f_order then in_order f_order g else
      if order =? any_order then in_order c_order g || in_order f_order g else false
  end.

Lemma fastest_twice order axes : fastest order (fastest order axes) = axes.
Proof. unfold fastest. destruct (order =? f_order); [reflexivity|apply rev_involutive]. Qed.

Lemma fill_dimensions order width axes : length (fill order width axes) = length axes.
Proof.
  assert (Hlen : forall xs n, length (forward n xs) = length xs).
  { intros xs. induction xs; intros n; simpl; auto. }
  unfold fill, fastest. destruct (order =? f_order); rewrite ?length_rev, Hlen, ?length_rev; auto.
Qed.

Lemma product_bound limit axes width :
  safe_products limit width axes -> 0 <= width * count axes <= limit.
Proof.
  revert width. induction axes as [|n rest IH]; intros width [Hwidth Hmore]; simpl.
  - unfold count. simpl. lia.
  - destruct Hmore as [_ Hnext]. specialize (IH _ Hnext). unfold count in *. simpl. nia.
Qed.

Lemma computed_steps axes width : check_steps width axes (forward width axes) = true.
Proof.
  revert width. induction axes as [|n rest IH]; intros; simpl; [reflexivity|].
  now rewrite Z.eqb_refl, orb_true_r, IH.
Qed.

Definition packed order width axes :=
  match axes with
  | [] => Geometry width width 0 None None None
  | _ :: _ => Geometry (width * count axes) width (length axes) (Some axes)
                     (Some (fill order width axes)) None
  end.

Lemma packed_valid order width axes :
  0 < width -> Forall (fun n => 0 <= n) axes -> valid_geometry (packed order width axes).
Proof.
  intros Hwidth Haxes. assert (0 <= count axes).
  { induction Haxes; unfold count in *; simpl in *; nia. }
  destruct axes as [|n rest].
  - simpl. unfold valid_geometry. simpl. repeat split; auto; nia.
  - unfold valid_geometry, packed. cbn [byte_count item_bytes dimensions shape strides suboffsets].
    rewrite fill_dimensions. repeat split; auto; [nia|discriminate].
Qed.

Lemma packed_order order width axes :
  in_order order (packed order width axes) = true.
Proof.
  destruct axes as [|n rest].
  - unfold in_order, packed. simpl. destruct (width =? 0), (order =? f_order); reflexivity.
  - unfold in_order, packed. cbn [byte_count shape strides item_bytes].
    destruct (_ =? 0); [reflexivity|].
    unfold fill. rewrite fastest_twice. apply computed_steps.
Qed.

Lemma packed_contiguous order width axes :
  order = c_order \/ order = f_order ->
  contiguous order (packed order width axes) = true /\
  contiguous any_order (packed order width axes) = true.
Proof.
  assert (Hsub : suboffsets (packed order width axes) = None) by (destruct axes; reflexivity).
  unfold contiguous. rewrite Hsub. intros [-> | ->].
  - change (in_order c_order (packed c_order width axes) = true /\
      (in_order c_order (packed c_order width axes) ||
       in_order f_order (packed c_order width axes)) = true).
    rewrite packed_order. auto.
  - change (in_order f_order (packed f_order width axes) = true /\
      (in_order c_order (packed f_order width axes) ||
       in_order f_order (packed f_order width axes)) = true).
    rewrite packed_order, orb_true_r. auto.
Qed.

Inductive motion :=
| Direct (delta : Z)
| Indirect (delta extra : Z).

Definition delta_of step := match step with Direct z | Indirect z _ => z end.

(* Indirect addressing adds the stride offset, reads a pointer, and
   only then adds the nonnegative suboffset to the loaded pointer. *)
Fixpoint path (steps indices subs : list Z) : list motion :=
  match steps, indices with
  | s :: tail, i :: rest =>
      let sub := hd (-1) subs in
      (if sub <? 0 then Direct (s*i) else Indirect (s*i) sub)
        :: path tail rest (tl subs)
  | _, _ => []
  end.

Definition moves g indices := path (option_list (strides g)) indices (option_list (suboffsets g)).

Definition valid_indices limit g indices :=
  valid_geometry g /\
  (dimensions g = 0%nat \/ supplied (strides g)) /\
  Forall2 (fun i n => 0 <= i < n) indices (option_list (shape g)) /\
  Forall (fun step => -(limit+1) <= delta_of step <= limit) (moves g indices).

Lemma scalar_path limit g indices :
  valid_indices limit g indices -> dimensions g = 0%nat ->
  indices = [] /\ moves g indices = [].
Proof.
  intros [[_ [_ Hg]] [_ [Hindices _]]] Hd.
  assert (Hshape : option_list (shape g) = []).
  { destruct (shape g) as [axes|]; [|reflexivity]. simpl. destruct Hg as [Hlen _].
    apply length_zero_iff_nil. lia. }
  rewrite Hshape in Hindices. inversion Hindices; subst. split; [reflexivity|].
  unfold moves. destruct (option_list (strides g)); reflexivity.
Qed.

Lemma direct_path steps indices :
  path steps indices [] = map (fun p => Direct (fst p * snd p)) (combine steps indices).
Proof.
  revert indices. induction steps as [|s tail IH]; intros [|i more]; simpl; auto.
  now rewrite IH.
Qed.

Lemma reversed_stride width n :
  path [-width] [n] [] = [Direct (-width * n)].
Proof. reflexivity. Qed.
