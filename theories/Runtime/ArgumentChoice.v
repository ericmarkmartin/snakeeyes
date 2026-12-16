From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Text Indexed TupleView
  GraphTuple ParseArgs ArgumentSlots GraphArguments.

Definition shape (allow_empty : bool) :=
  if allow_empty then Pattern 0 1 0 else Pattern 1 0 0.
Lemma one_output allow_empty : arity (shape allow_empty) = 1.
Proof. by destruct allow_empty. Qed.
Lemma valid_shape {O : Type} allow_empty bytes (t : O) :
  matches (shape allow_empty) bytes -> valid TupleInput (shape allow_empty) bytes (Some t).
Proof.
  intros Hm. unfold valid. rewrite one_output.
  split; first done. split; first by destruct allow_empty. split; [lia|done].
Qed.

Section Choice.
  Context {W O E : Type}.
  Variable m : parser W O E.
  Variable allow_empty : bool.
  Variable t : O.
  Local Notation action := (parse m TupleInput (shape allow_empty) (Some t)).

  (* The optional client initializes its local slot with t. With one
     supplied argument an O conversion overwrites it, including when
     the object is Python None. Errors skip the load entirely. *)
  Definition selected (out : report O E) : api_result O E :=
    match status out with
    | Raised e => Raised e
    | Returned _ =>
        match writes out with Some x :: _ => Returned x | _ => Returned t end
    end.
  Definition choose : effect W O E :=
    λ w answer after, exists out, action w out after /\ answer = selected out.

  Lemma cases w out after :
    action w out after ->
    (exists e, out = rejected e) \/
    (after = w /\ allow_empty = true /\ contents (arrays m) TuplePayload w t = Some [] /\
      out = accepted []) \/
    (exists x, after = w /\ contents (arrays m) TuplePayload w t = Some [x] /\
      out = accepted [x]).
  Proof.
    intros Hrun. destruct (status out) as [[]|e] eqn:Hstatus; last first.
    { left. exists e. have Hwrites := proj1 (positional_failure _ _ _ _ _ _ _ _ Hrun Hstatus).
      destruct out. simpl in *. by subst. }
    right. rewrite tuple_equiv one_output in Hrun.
    destruct (unpack_success _ _ _ _ _ _ _ Hrun Hstatus)
      as (xs & Hxs & [Hmin Hmax] & -> & ->).
    destruct xs as [|x [|y xs]]; simpl in Hmax; try lia.
    - left. destruct allow_empty; first done. simpl in Hmin. lia.
    - right. by exists x.
  Qed.

  Lemma choose_success w x after :
    choose w (Returned x) after ->
    after = w /\ ((allow_empty = true /\ contents (arrays m) TuplePayload w t = Some [] /\
      x = t) \/ contents (arrays m) TuplePayload w t = Some [x]).
  Proof.
    intros [out [Hrun Hx]]. apply cases in Hrun as
      [[e ->]|[(-> & Hempty & Ht & ->)|[y (-> & Ht & ->)]]]; simpl in Hx; try done.
    - injection Hx as ->. split; first done. by left.
    - injection Hx as ->. split; first done. by right.
  Qed.
End Choice.

Section Graph.
  Context `{Countable Id}.
  Variable system typ : Id.
  Variable allow_empty : bool.
  Variable t : Id.
  Local Notation model := (arguments system typ).
  Local Notation action := (parse model TupleInput (shape allow_empty) (Some t)).

  Definition decision (h : object_heap Id) : report Id Id :=
    match read_tuple h t with
    | None => rejected system
    | Some [] => if allow_empty then accepted [] else rejected typ
    | Some [y] => accepted [y]
    | _ => rejected typ
    end.

  Definition answer h := selected t (decision h).
  Definition initial (old : option Id) := if allow_empty then Some t else old.
  Definition result_word h old :=
    match answer h with Returned y => Some y | Raised _ => initial old end.

  Lemma decision_exact h out after :
    action h out after <-> out = decision h /\ after = h.
  Proof.
    rewrite /parse complete_exact /decision /decide /unpack.
    change (contents _ _ h t) with (read_tuple h t).
    destruct (read_tuple h t) as [[|x [|y xs]]|], allow_empty; done.
  Qed.

  Lemma choice_exact h : effect_at (choose model allow_empty t) h (answer h) h.
  Proof.
    intros out after. split.
    - intros [r [Hr ->]]. apply decision_exact in Hr as [-> ->]. done.
    - intros [-> ->]. exists (decision h). split; last done. by apply decision_exact.
  Qed.

  Lemma patch_choice h old :
    patch Some [initial old] (writes (decision h)) = [result_word h old].
  Proof.
    unfold result_word, initial, answer, decision.
    by destruct (read_tuple h t) as [[|x [|y xs]]|], allow_empty.
  Qed.

  Lemma choice_live h y :
    heap_closed h -> live h t -> answer h = Returned y -> live h y.
  Proof.
    intros Hclosed Ht. unfold answer, decision.
    destruct (read_tuple h t) as [[|x [|z xs]]|] eqn:Hxs; try done.
    - by destruct allow_empty; [intros [= <-]|].
    - intros [= <-]. have Hlive := tuple_live h t [x] Hclosed Hxs.
      by inversion Hlive.
  Qed.
End Graph.
