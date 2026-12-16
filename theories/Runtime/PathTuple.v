From Stdlib Require Import List Bool ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Objects
  Indexed TupleView ParseArgs ParseUnits ParseConverters UnitProgram ConverterFormat
  PathConversion PathGraph PathCodec PathRun.

(* Only the class member changes during a getter. The tuples remain
   intact across all callbacks, even when two positions alias. *)
Definition members (t : nat) :=
  if base.decide (t = single_args) is left _ then Some [receiver] else
  if base.decide (t = pair_args) is left _ then Some [receiver;receiver] else
  if base.decide (t = triple_args) is left _ then Some [receiver;receiver;nul_text] else None.

Lemma tuple_view w t : read_tuple (heap w) t = members t.
Proof.
  rewrite /read_tuple /heap /snapshot.
  destruct (base.decide (t = 2)) as [->|H2].
  { rewrite lookup_insert_eq. by destruct (swapped w). }
  rewrite lookup_insert_ne; last congruence.
  destruct (base.decide (t = 3)) as [->|H3].
  { rewrite lookup_insert_eq. by destruct (selected (policy w)). }
  rewrite lookup_insert_ne; last congruence.
  rewrite /reserved /members.
  destruct (base.decide (t = single_args)) as [->|H]; first by rewrite lookup_insert_eq.
  rewrite lookup_insert_ne; last congruence.
  destruct (base.decide (t = pair_args)) as [->|H']; first by rewrite lookup_insert_eq.
  rewrite lookup_insert_ne; last congruence.
  destruct (base.decide (t = triple_args)) as [->|H'']; first by rewrite lookup_insert_eq.
  rewrite lookup_insert_ne; last congruence.
  rewrite !lookup_insert lookup_gset_to_gmap. repeat case_decide; done.
Qed.

Definition children t := default [] (members t).
Lemma member_leaves t : Forall (λ x, children x = []) (children t).
Proof. rewrite {2}/children /members. repeat case_decide; repeat constructor. Qed.

Definition failure (why : ParseArgs.problem) (w : scene) :=
  (match why with WrongCount => type_error | _ => system_error end,w).

Definition arrays : array_model scene nat nat :=
  {| contents := λ k w t, match k with
       | TuplePayload => read_tuple (heap w) t | ListPayload => None end;
     index_failure := λ _ _ _ _, False;
     release_item := λ _ _ _, False;
     commit_list := λ _ _ _ _, False |}.
Definition args : parser scene nat nat := Parser arrays (λ why, reported (failure why)).
Definition units := path_units args model.


Definition read_args n count t w :=
  (prepare units failure n count t w).1.

Lemma prepared_ok n count t w :
  preflight units n count t w (read_args n count t w) w.
Proof.
  apply (prepared units failure (λ _, eq_refl) n count t w). split; first done.
  rewrite /prepare. destruct (contents _ _ _ _) as [xs|]; last done.
  by destruct (_ && _)%bool.
Qed.

Lemma read_ok n count t w xs :
  read_args n count t w = Returned xs -> children t = xs.
Proof.
  rewrite /read_args /prepare.
  change (contents (ParseArgs.arrays (arguments units)) TuplePayload w t) with
    (read_tuple (heap w) t).
  rewrite tuple_view /children. destruct (members t) as [ys|]; last discriminate.
  destruct (_ && _)%bool; last discriminate. by intros [= <-].
Qed.

Lemma error_live n count t w e :
  read_args n count t w = Raised e -> live (heap w) e.
Proof.
  rewrite /read_args /prepare.
  destruct (contents _ _ _ _) as [xs|]; first destruct (_ && _)%bool; try discriminate;
    intros [= <-]; apply constant_live, list_elem_of_In; vm_compute;
    repeat first [left; reflexivity | right].
Qed.

Definition visit kind x w :=
  let r := PathRun.execute kind x w in (register r.1,r.2).
Definition undo (_ : path_kind) y e := free y (Some e).

Lemma visit_ok kind x : implements (advance units kind x) (visit kind x).
Proof.
  intros w out after. rewrite /visit. split.
  - intros (r & -> & H). by apply (convert_exact kind x w) in H as [-> ->].
  - intros [-> ->]. exists (PathRun.execute kind x w).1. split; first done.
    by apply (convert_exact kind x w).
Qed.

Definition worker := UnitProgram.invoke units visit undo failure.
Theorem worker_ok n us t w r after :
  parse units n us t w r after <-> r = (worker n us t w).1 /\ after = (worker n us t w).2.
Proof. exact (parsed units visit undo visit_ok (λ _ _ _ _ _, iff_refl _) failure
  (λ _, eq_refl) n us t w r after). Qed.
