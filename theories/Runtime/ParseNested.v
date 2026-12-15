From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits ParseGrouping.

Definition status (E : Type) := api_result unit (fault E).
Definition action (W O Y E : Type) :=
  (O -> W -> list (progress Y) -> status E -> W -> Prop)%type.
Definition traversal (W O Y E : Type) :=
  (O -> nat -> W -> list (progress Y) -> status E -> W -> Prop)%type.

(* An ordinary conversion that sets its own exception can be used
   unchanged. A converter that only returns a diagnostic supplies a
   delayed fault instead. Its caller sets the exception after unwinding. *)
Definition convert (W O A Y E : Type) :=
  (A -> O -> W -> unit_result Y (fault E) -> W -> Prop)%type.
Definition lift {Y E} (r : unit_result Y E) : unit_result Y (fault E) :=
  match r with
  | Returned y => Returned y
  | Raised (written,e) => Raised (written,Pending e)
  end.
Definition immediate {W O A Y E} (m : unit_model W O A Y E) : convert W O A Y E :=
  λ a x w out after, exists r, advance m a x w r after /\ out = lift r.

Definition valid {W O A Y E} (m : unit_model W O A Y E) fs fmt :=
  depth fs < 29 /\ bounded fs /\ length (leaves fs) <= 8 /\
  matches_body (parentheses (render (spelling m) fs)) fmt.

Section Nested.
  Context {W O A Y E : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable visit : convert W O A Y E.
  Local Notation blank := (repeat (@Skipped Y)).

  Definition leaf a : action W O Y E :=
    λ x w ps out after, exists r, visit a x w r after /\
      ps = [step_of r] /\ out = status_of r.

  Definition gate count width (read : traversal W O Y E) : action W O Y E :=
    λ x w ps out after, exists r mid, inspect ops count x w r mid /\
      match r with
      | Raised f => ps = blank width /\ out = Raised f /\ after = mid
      | Returned _ => read x 0 mid ps out after
      end.

  Definition end_fields : traversal W O Y E :=
    λ _ _ w ps out after, ps = [] /\ out = Returned tt /\ after = w.

  (* Each owned item is released after its entire sub-conversion.
     Only a success permits the next fetch. No rollback is run here. *)
  Definition more width rest (head : action W O Y E) (tail : traversal W O Y E) :
      traversal W O Y E :=
    λ x i w ps out after, exists got ready, fetch ops x i w got ready /\
      match got with
      | Raised f => ps = blank (width + rest) /\ out = Raised f /\ after = ready
      | Returned y =>
          exists prefix seen mid released,
            head y ready prefix seen mid /\
            release ops y (indicator seen) mid released /\
            match seen with
            | Raised f => ps = prefix ++ blank rest /\ out = Raised (at_index i f) /\ after = released
            | Returned _ => exists suffix, tail x (S i) released suffix out after /\ ps = prefix ++ suffix
            end
      end.

  Fixpoint walk (fs : fields A) : traversal W O Y E :=
    match fs with
    | EndFields => end_fields
    | Field a rest => more 1 (length (leaves rest)) (leaf a) (walk rest)
    | Group inside rest =>
        let n := length (leaves inside) in
        more n (length (leaves rest)) (gate (members inside) n (walk inside)) (walk rest)
    end.

  Definition group fs : action W O Y E := gate (members fs) (length (leaves fs)) (walk fs).

  Definition fixed width (read : traversal W O Y E) :=
    forall x i w ps out after, read x i w ps out after -> length ps = width.
  Definition sized width (read : action W O Y E) :=
    forall x w ps out after, read x w ps out after -> length ps = width.

  Lemma leaf_size a : sized 1 (leaf a).
  Proof. by intros x w ps out after (r & _ & -> & _). Qed.

  Lemma gate_size count width read : fixed width read -> sized width (gate count width read).
  Proof.
    intros H x w ps out after ([[]|f] & mid & _ & Hrun).
    - by eapply H; eauto.
    - destruct Hrun as [-> _]. by rewrite repeat_length.
  Qed.

  Lemma more_size width rest head tail :
    sized width head -> fixed rest tail -> fixed (width + rest) (more width rest head tail).
  Proof.
    intros Hhead Htail x i w ps out after ([y|f] & ready & _ & H).
    - destruct H as (prefix & seen & mid & released & Hfirst & _ & H).
      have He := Hhead _ _ _ _ _ Hfirst.
      destruct seen as [[]|f].
      + destruct H as (suffix & Hrun & ->). by rewrite length_app He (Htail _ _ _ _ _ _ Hrun).
      + destruct H as [-> _]. by rewrite length_app He repeat_length.
    - destruct H as [-> _]. by rewrite repeat_length.
  Qed.

  Lemma walk_size fs : fixed (length (leaves fs)) (walk fs).
  Proof.
    induction fs as [|a rest IH|inside IH rest HR].
    - by intros x i w ps out after [-> _].
    - exact (more_size 1 _ _ _ (leaf_size a) IH).
    - cbn [leaves walk]. rewrite length_app. apply more_size; [by apply gate_size|done].
  Qed.

  Lemma group_size fs : sized (length (leaves fs)) (group fs).
  Proof. apply gate_size, walk_size. Qed.

  Variable m : unit_model W O A Y E.
  Definition parse fs x w r after :=
    exists ps seen mid out failed, group fs x w ps seen mid /\
      settle ops seen mid out failed /\
      complete m (leaves fs) ps out failed after /\ r = finished ps out.

  Lemma output_count fs x w r after :
    parse fs x w r after -> length (outputs r) = length (leaves fs).
  Proof.
    intros (ps & seen & mid & out & failed & H & _ & _ & ->).
    rewrite /= length_fmap. exact (group_size fs _ _ _ _ _ H).
  Qed.

  Lemma no_leaf fs x w e after :
    (exists f mid, inspect ops (members fs) x w (Raised f) mid /\
      settle ops (Raised f) mid (Raised e) after) ->
    parse fs x w (before_first (length (leaves fs)) e) after.
  Proof.
    intros (f & mid & Hcheck & Hreport).
    exists (blank (length (leaves fs))),(Raised f),mid,(Raised e),after.
    split; first by exists (Raised f),mid. split; first done.
    generalize (leaves fs). intros us. split.
    - cbn [complete]. by induction us.
    - unfold before_first,finished. f_equal. generalize (length us). intros n.
      induction n; first done. cbn [repeat]. by rewrite fmap_cons IHn.
  Qed.

  (* A tuple entry point receives one outer argument. It performs this
     tuple and arity check before consulting the nested sequence. *)
  Definition tuple fs t w r after :=
    exists supplied ready, preflight m 1 1 t w supplied ready /\
      match supplied with
      | Returned [x] => parse fs x ready r after
      | Returned _ => False
      | Raised e => r = before_first (length (leaves fs)) e /\ after = ready
      end.

  Lemma tuple_one fs t x w r after :
    Indexed.contents (arrays (arguments m)) Indexed.TuplePayload w t = Some [x] ->
    tuple fs t w r after <-> parse fs x w r after.
  Proof.
    intros Htuple. rewrite /tuple /preflight Htuple /= /succeed. split.
    - by intros (supplied & ready & [-> ->] & H).
    - intros H. by exists (Returned [x]),w.
  Qed.
End Nested.
