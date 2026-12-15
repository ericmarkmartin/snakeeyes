From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Length Indexed Protocol.

(* The interior of a parenthesized argument. A nested group counts
   as one input for its parent, however many destinations it uses. *)
Inductive fields (A : Type) :=
| EndFields
| Field (unit : A) (rest : fields A)
| Group (inside rest : fields A).
Arguments EndFields {A}.
Arguments Field {A} _ _.
Arguments Group {A} _ _.

Fixpoint members {A} (fs : fields A) :=
  match fs with
  | EndFields => 0
  | Field _ rest | Group _ rest => S (members rest)
  end.

Fixpoint leaves {A} (fs : fields A) :=
  match fs with
  | EndFields => []
  | Field a rest => a :: leaves rest
  | Group inside rest => leaves inside ++ leaves rest
  end.

Fixpoint depth {A} (fs : fields A) :=
  match fs with
  | EndFields => 0
  | Field _ rest => depth rest
  | Group inside rest => Nat.max (S (depth inside)) (depth rest)
  end.

Fixpoint translate {A B} (f : A -> B) (fs : fields A) :=
  match fs with
  | EndFields => EndFields
  | Field a rest => Field (f a) (translate f rest)
  | Group inside rest => Group (translate f inside) (translate f rest)
  end.

Lemma translate_members {A B} (f : A -> B) fs :
  members (translate f fs) = members fs.
Proof. induction fs; simpl; congruence. Qed.

Lemma translate_leaves {A B} (f : A -> B) fs :
  leaves (translate f fs) = f <$> leaves fs.
Proof.
  induction fs; simpl; first done.
  - by f_equal.
  - by rewrite fmap_app IHfs1 IHfs2.
Qed.

Lemma leaf_count {A B} (f : A -> B) fs :
  length (leaves (translate f fs)) = length (leaves fs).
Proof. by rewrite translate_leaves length_fmap. Qed.

Definition parentheses (body : text) := 40%Z :: body ++ [41%Z].
Fixpoint render {A} (spell : A -> text) (fs : fields A) :=
  match fs with
  | EndFields => []
  | Field a rest => spell a ++ render spell rest
  | Group inside rest => parentheses (render spell inside) ++ render spell rest
  end.

(* Include empty groups in the bound on each immediate member count. *)
Fixpoint bounded {A} (fs : fields A) : Prop :=
  match fs with
  | EndFields => True
  | Field _ rest => (Z.of_nat (members rest) < 2147483647)%Z /\ bounded rest
  | Group inside rest => (Z.of_nat (members rest) < 2147483647)%Z /\ bounded inside /\ bounded rest
  end.

Inductive reason :=
| NeedSequence (required : nat)
| WrongLength (required : nat) (observed : Z)
| NotRetrievable
| BadConversion.

(* An item lookup error is cleared before unwinding parent references.
   A conversion or length call may instead leave its own error pending.
   CPython's seterror only constructs a diagnostic in the former case
   or on a mismatch with no exception. *)
Inductive fault (E : Type) :=
| Pending (e : E)
| Diagnostic (path : list nat) (why : reason).
Arguments Pending {E} _.
Arguments Diagnostic {E} _ _.

Definition at_index {E} i (failure : fault E) :=
  match failure with
  | Pending e => Pending e
  | Diagnostic path why => Diagnostic (i :: path) why
  end.

Definition indicator {X E} (out : api_result X (fault E)) :=
  match out with Raised (Pending e) => Some e | _ => None end.

Record sequence_ops (W O E : Type) (max : Z) := Sequences {
  sequence : sequence_model W O E max;
  dictionary : W -> O -> bool;
  bytes : W -> O -> bool;
  clear : E -> W -> W -> Prop;
  release : O -> option E -> W -> W -> Prop;
  diagnose : list nat -> reason -> W -> E -> W -> Prop
}.
Arguments Sequences {W O E max} _ _ _ _ _ _.
Arguments sequence {W O E max} _.
Arguments dictionary {W O E max} _.
Arguments bytes {W O E max} _.
Arguments clear {W O E max} _.
Arguments release {W O E max} _.
Arguments diagnose {W O E max} _.

Section Sequence.
  Context {W O E : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Local Notation seq := (sequence ops).
  Local Notation result := (api_result unit (fault E)).

  Definition eligible x w :=
    negb (dictionary ops w x) && has_action seq Fetch w x && negb (bytes ops w x).

  Lemma protocol x w capabilities :
    capabilities DictFamily = dictionary ops w x ->
    capabilities SequenceItem = has_action seq Fetch w x ->
    eligible x w = (supports CheckSequence capabilities && negb (bytes ops w x)).
  Proof. intros Hd Hs. by rewrite /supports Hd Hs. Qed.

  Definition measured count (r : api_result (length_value max) E) : result :=
    match r with
    | Raised e => Raised (Pending e)
    | Returned n =>
        if Z.eqb (length_Z n) (Z.of_nat count) then Returned tt
        else Raised (Diagnostic [] (WrongLength count (length_Z n)))
    end.

  Definition inspect count x : effect W unit (fault E) :=
    λ w out after, if eligible x w then
      exists r, seq_length seq x w r after /\ out = measured count r
    else out = Raised (Diagnostic [] (NeedSequence count)) /\ after = w.

  (* Read through the current sequence slots at each nonnegative index.
     A failed read first releases the original exception through clear. *)
  Definition fetch x i : effect W O (fault E) :=
    λ w out after, exists got mid, sequence_read seq x w (Z.of_nat i) got mid /\
      match got with
      | Returned y => out = Returned y /\ after = mid
      | Raised e => out = Raised (Diagnostic [i] NotRetrievable) /\ clear ops e mid after
      end.

  Definition settle (status : result) : effect W unit E :=
    match status with
    | Returned _ => succeed tt
    | Raised (Pending e) => λ w out after, out = Raised e /\ after = w
    | Raised (Diagnostic path why) => reject (diagnose ops path why)
    end.

  Lemma inspected count x w after :
    inspect count x w (Returned tt) after <->
    eligible x w = true /\ exists n,
      seq_length seq x w (Returned n) after /\ length_Z n = Z.of_nat count.
  Proof.
    rewrite /inspect. destruct (eligible x w); last by split; intros [H _].
    split.
    - intros ([n|e] & Hn & He); last done. split; first done.
      exists n. split; first done. rewrite /measured in He.
      destruct (Z.eqb _ _) eqn:H; last done. by apply Z.eqb_eq.
    - intros [_ [n [Hn Hval]]]. exists (Returned n). by rewrite /measured Hval Z.eqb_refl.
  Qed.

  Lemma fetched x i y w after :
    fetch x i w (Returned y) after <-> sequence_read seq x w (Z.of_nat i) (Returned y) after.
  Proof.
    split.
    - intros ([a|e] & mid & H & [He Hafter]); last done. subst mid. by injection He as ->.
    - intros H. by exists (Returned y),after.
  Qed.

  Lemma unavailable x i w f after :
    fetch x i w (Raised f) after <->
    f = Diagnostic [i] NotRetrievable /\
    exists e mid, sequence_read seq x w (Z.of_nat i) (Raised e) mid /\ clear ops e mid after.
  Proof.
    split.
    - intros ([a|e] & mid & H & [He Hclear]); first done.
      injection He as ->. split; first done. by exists e,mid.
    - intros [-> [e [mid [H Hclear]]]]. by exists (Raised e),mid.
  Qed.
End Sequence.
