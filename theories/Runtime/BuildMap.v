From Stdlib Require Import List Bool PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain.

(* Pairing uses direct children of the dictionary, never a flattened
   list of variadic arguments. A converter counts as one child. *)
Fixpoint pairs {A} (xs : list A) : option (list (A * A)) :=
  match xs with
  | [] => Some []
  | [_] => None
  | k :: v :: more => option_map (cons (k,v)) (pairs more)
  end.

Fixpoint units {A} (ps : list (A * A)) :=
  match ps with
  | [] => []
  | (k,v) :: more => k :: v :: units more
  end.

Lemma by_pairs {A} (P : list A -> Prop) :
  P [] -> (∀ x, P [x]) -> (∀ x y xs, P xs -> P (x :: y :: xs)) -> ∀ xs, P xs.
Proof.
  intros Hnil Hone Hboth. fix IH 1. intros [|x [|y xs]]; [done|apply Hone|].
  apply Hboth. apply IH.
Qed.

Definition both {A B} (f : A -> B) (p : A * A) := (f p.1, f p.2).

Lemma pairs_units {A} (ps : list (A * A)) : pairs (units ps) = Some ps.
Proof. induction ps as [|[k v] ps IH]; first done. by simpl; rewrite IH. Qed.

Lemma units_pairs {A} (xs : list A) ps : pairs xs = Some ps -> units ps = xs.
Proof.
  revert ps. induction xs as [|k|k v more IH] using by_pairs; intros ps; simpl.
  - by intros [= <-].
  - done.
  - destruct (pairs more) as [rest|] eqn:H; last done.
    intros [= <-]. by rewrite /= (IH rest eq_refl).
Qed.

Lemma odd {A} (xs : list A) : pairs xs = None <-> Nat.odd (length xs) = true.
Proof.
  induction xs as [|k|k v more IH] using by_pairs; first done; [done|].
  change (option_map (cons (k,v)) (pairs more) = None <-> Nat.odd (length more) = true).
  rewrite -IH. destruct (pairs more); naive_solver.
Qed.

Lemma pairs_map {A B} (f : A -> B) (xs : list A) :
  pairs (f <$> xs) = option_map (fmap (both f)) (pairs xs).
Proof.
  induction xs as [|k|k v more IH] using by_pairs; try done.
  change (option_map (cons (f k,f v)) (pairs (f <$> more)) =
    option_map (fmap (both f)) (option_map (cons (k,v)) (pairs more))).
  by rewrite IH; destruct (pairs more).
Qed.

Lemma units_map {A B} (f : A -> B) (ps : list (A * A)) :
  units (both f <$> ps) = f <$> units ps.
Proof.
  induction ps as [|[k v] rest IH]; first done.
  exact (f_equal (cons (f k)) (f_equal (cons (f v)) IH)).
Qed.

Record mapping (W O E : Type) := Mapping {
  fresh : effect W O E;
  assign : O -> O -> O -> effect W unit E;
  malformed : W -> E -> W -> Prop
}.
Arguments Mapping {W O E} _ _ _.
Arguments fresh {W O E} _.
Arguments assign {W O E} _.
Arguments malformed {W O E} _.

Section Dictionary.
  Context {W O E : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable ops : mapping W O E.
  Local Notation task := (effect W O E).

  Definition failure (more : list task) (live : list O) original : task :=
    λ w out after, exists e cleaned, out = Raised e /\
      discard m replace more original w e cleaned /\ dispose m live e cleaned after.

  Definition insert d k v (more : list task) (next : task) : task :=
    λ w out after, exists status mid, assign ops d k v w status mid /\
      match status with
      | Raised e => failure more [k;v;d] e mid out after
      | Returned _ => exists one two, release m k None mid one /\
            release m v None one two /\ next two out after
      end.

  Fixpoint entries (ps : list (task * task)) (d : O) : task :=
    λ w out after,
      match ps with
      | [] => succeed d w out after
      | (key,value) :: more =>
          exists got mid, key w got mid /\
          match got with
          | Raised e => failure (value :: units more) [d] e mid out after
          | Returned k => exists item ready, value mid item ready /\
              match item with
              | Raised e => failure (units more) [k;d] e ready out after
              | Returned v => insert d k v (units more) (entries more d) ready out after
              end
          end
      end.

  Definition dictionary (jobs : list task) : task := λ w out after,
    match pairs jobs with
    | None => exists e mid, malformed ops w e mid /\ failure jobs [] e mid out after
    | Some ps => exists initial mid, fresh ops w initial mid /\
        match initial with
        | Raised e => failure jobs [] e mid out after
        | Returned d => entries ps d mid out after
        end
    end.

  Lemma bad_count jobs w out after :
    Nat.odd (length jobs) = true ->
    dictionary jobs w out after <->
    exists e original mid, out = Raised e /\ malformed ops w original mid /\
                           discard m replace jobs original mid e after.
  Proof.
    intros H. apply odd in H. rewrite /dictionary H. split.
    - intros (err & mid & Hbad & e & ready & -> & Hdiscard & Hdone).
      change (after = ready) in Hdone. subst ready. by exists e,err,mid.
    - intros (e & err & mid & -> & Hbad & Hdiscard).
      exists err,mid. split; first done. by exists e,after.
  Qed.

  (* The final dictionary is the one allocated at the start. Its
     contents can have changed during assignment or either release. *)
  Fixpoint updates (ps : list (task * task)) d (w after : W) : Prop :=
    match ps with
    | [] => after = w
    | (key,value) :: more =>
        exists k mid v ready written one two,
          key w (Returned k) mid /\ value mid (Returned v) ready /\
          assign ops d k v ready (Returned tt) written /\
          release m k None written one /\ release m v None one two /\
          updates more d two after
    end.

  Lemma entries_success ps d w x after :
    entries ps d w (Returned x) after <-> x = d /\ updates ps d w after.
  Proof.
    revert w. induction ps as [|[key value] rest IH]; intros w; split.
    - by intros [[= ->] ->].
    - by intros [-> ->].
    - intros ([k|e] & mid & Hk & H); last by destruct H as (err & cleaned & He & _).
      destruct H as ([v|e] & ready & Hv & H); last by destruct H as (err & cleaned & He & _).
      destruct H as ([[]|e] & written & Hput & H); last by destruct H as (err & cleaned & He & _).
      destruct H as (one & two & Hdk & Hdv & H).
      apply IH in H as [-> Hrest]. split; first done. by exists k,mid,v,ready,written,one,two.
    - intros [He (k & mid & v & ready & written & one & two & Hk & Hv & Hi & Hdk & Hdv & Hr)].
      exists (Returned k),mid. split; first done.
      exists (Returned v),ready. split; first done.
      exists (Returned tt),written. split; first done.
      exists one,two. split; first done. split; first done. by apply IH.
  Qed.

  Theorem success jobs w x after :
    dictionary jobs w (Returned x) after <->
    exists ps mid, pairs jobs = Some ps /\ fresh ops w (Returned x) mid /\ updates ps x mid after.
  Proof.
    rewrite /dictionary. destruct (pairs jobs) as [ps|] eqn:H; split.
    - intros ([d|e] & mid & Hnew & Hrun); last by destruct Hrun as (err & cleaned & He & _).
      apply entries_success in Hrun as [-> Hu]. by exists ps,mid.
    - intros (rest & mid & [= <-] & Hnew & Hu).
      exists (Returned x),mid. split; first done. by apply entries_success.
    - by intros (err & mid & Hbad & e & cleaned & Hout & _).
    - by intros (rest & mid & Hbad & _).
  Qed.

  Lemma release_after_assignment_error d k v more next w e after :
    assign ops d k v w (Raised e) after ->
    forall final out, failure more [k;v;d] e after out final ->
    insert d k v more next w out final.
  Proof. intros H final out Hfail. by exists (Raised e),after. Qed.

  Lemma cleanup more k v d err w e after :
    failure more [k;v;d] err w (Raised e) after <->
    exists cleaned one two, discard m replace more err w e cleaned /\
      release m k (Some e) cleaned one /\ release m v (Some e) one two /\
      release m d (Some e) two after.
  Proof.
    split.
    - intros (f & mid & [= <-] & Hd & one & Hk & two & Hv & last & Hdict & ->).
      by exists mid,one,two.
    - intros (mid & one & two & Hd & Hk & Hv & Hdict).
      exists e,mid. split; first done. split; first done.
      exists one. split; first done. exists two. split; first done. by exists after.
  Qed.
End Dictionary.
