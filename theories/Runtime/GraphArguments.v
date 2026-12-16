From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Indexed TupleView
  GraphTuple ParseArgs ObjectFormat ArgumentSlots.

(* This profile reserves two exception instances. Invalid call shapes
   use the system error. A valid tuple with the wrong cardinality uses
   the type error. The graph does not change on either diagnostic. *)
Section Arguments.
  Context `{Countable Id}.
  Variable system typ : Id.
  Implicit Types (h : object_heap Id) (arg : option Id).
  Definition issue why := match why with WrongCount => typ | _ => system end.
  Definition arguments : parser (object_heap Id) Id Id :=
    Parser (tuple_arrays system) (λ why h e after, e = issue why /\ after = h).

  Definition publish (decision : report Id problem) : report Id Id :=
    Report (writes decision)
      (match status decision with
       | Returned _ => Returned tt
       | Raised why => Raised (issue why)
       end).

  Lemma complete_exact decision h out after :
    complete arguments decision h out after <-> out = publish decision /\ after = h.
  Proof.
    destruct decision as [changes [[]|why]], out as [ws result].
    - simpl. unfold complete, publish. simpl.
      split; [by intros [-> [-> ->]]|by intros [[= -> ->] ->]].
    - unfold complete, publish, reject. simpl.
      split; [by intros [-> [e [-> [-> ->]]]]|].
      intros [[= -> ->] ->]. split; first done. by exists (issue why).
  Qed.

  Inductive request :=
  | Format (how : convention) (arg : option Id) (bytes : text)
  | Counts (arg : option Id) (lo hi : nat).

  (* Inputs supply bytes and output addresses. The decoded pattern is
     internal to the parser, so the caller cannot choose the split. *)
  Definition inspect h request : option (report Id Id) :=
    match request with
    | Format how arg bytes =>
        (λ p, publish (decide arguments how p arg h)) <$> read bytes
    | Counts (Some t) lo hi => Some (publish (unpack arguments lo hi h t))
    | Counts None _ _ => Some (rejected system)
    end.

  Definition supplied h arg := match arg with None => True | Some x => live h x end.
  Definition fits h n (out : report Id Id) :=
    length (writes out) <= n /\
    match status out with
    | Returned _ => Forall (live h) (omap id (writes out))
    | Raised e => writes out = [] /\ (e = system \/ e = typ)
    end.

  Lemma rejected_fits h n why : fits h n (publish (rejected why)).
  Proof. unfold fits, publish, rejected. simpl. split; [lia|split; first done].
    destruct why; simpl; auto.
  Qed.

  Lemma accepted_fits h n xs :
    length xs <= n -> Forall (live h) xs -> fits h n (publish (accepted xs)).
  Proof.
    intros Hlen Hlive. unfold fits, publish, accepted. simpl.
    split; first by rewrite length_fmap.
    by rewrite written_objects.
  Qed.

  Lemma tuple_live h t xs :
    heap_closed h -> read_tuple h t = Some xs -> Forall (live h) xs.
  Proof.
    intros Hclosed Hxs. apply read_tuple_exact in Hxs as (d & Hd & Hkind).
    apply Forall_forall. intros x Hx. apply (proj1 (Hclosed _ _ Hd)).
    right; right; right. by rewrite Hkind.
  Qed.

  Lemma unpack_fits h n t lo hi :
    heap_closed h -> hi <= n -> fits h n (publish (unpack arguments lo hi h t)).
  Proof.
    intros Hclosed Hlen. rewrite /unpack. change (contents _ _ h t) with (read_tuple h t).
    destruct (read_tuple h t) as [xs|] eqn:Hxs; last apply rejected_fits.
    destruct (_ && _)%bool eqn:Hcount; last apply rejected_fits.
    rewrite andb_true_iff !Nat.leb_le in Hcount. apply accepted_fits; first lia.
    exact (tuple_live _ _ _ Hclosed Hxs).
  Qed.

  Lemma decide_fits how p arg h :
    heap_closed h -> supplied h arg ->
    fits h (arity p) (publish (decide arguments how p arg h)).
  Proof.
    intros Hclosed Harg. destruct how.
    - unfold decide, single.
      destruct (required p) as [|[|r]], (arity p) as [|[|a]], arg;
        try apply rejected_fits; apply accepted_fits; simpl in *; auto.
    - destruct arg; first by apply unpack_fits. apply rejected_fits.
  Qed.

  Theorem parse_answer how p arg bytes h :
    valid how p bytes arg -> heap_closed h -> supplied h arg ->
    ∃ r, inspect h (Format how arg bytes) = Some r ∧ fits h (arity p) r ∧
      ∀ out after, parse arguments how p arg h out after <-> out = r /\ after = h.
  Proof.
    intros (Hmatch & Hkw & _) Hclosed Harg.
    rewrite /inspect (read_matches p bytes Hmatch Hkw) /=.
    eexists. split; first done. split; first by apply decide_fits.
    intros out after. apply complete_exact.
  Qed.

  Theorem unpack_answer n t lo hi h :
    hi <= n -> heap_closed h ->
    ∃ r, inspect h (Counts (Some t) lo hi) = Some r ∧ fits h n r ∧
      ∀ out after, unpack_tuple arguments lo hi t h out after <-> out = r /\ after = h.
  Proof.
    intros Hle Hclosed. eexists. split; first done. split; first by apply unpack_fits.
    intros out after. apply complete_exact.
  Qed.
End Arguments.
