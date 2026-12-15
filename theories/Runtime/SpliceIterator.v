From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed Slices SequenceStorage
  SequenceSplice GraphCollection GraphCollectionAPI GraphList GraphListEdit GraphSplice
  SplicePreparation SpliceExecution.
Import ListNotations.

(* One possible foreign iterable appends itself to the receiving list
   before yielding itself. It can also raise after the append. *)
Section Iterable.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Variable fail_after : bool.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation src := (source_id cfg).
  Local Notation accepts w x xs := (admit_size (edits space) w x (S (length xs))).
  Implicit Types (w : state) (x y : Id) (h : sequence_header Id) (xs : list Id).

  Definition updated w x xs y :=
    if accepts w x xs then xs ++ [y] else xs.

  Definition next w x h xs y :=
    if accepts w x xs then edit w x h (xs ++ [y]) else w.

  Definition answer w x xs y : api_result (list Id) Id :=
    if accepts w x xs && negb fail_after then Returned [y] else Raised (memory cfg).

  Lemma after_row w x h xs y :
    row w x h xs -> row (next w x h xs y) x h (updated w x xs y).
  Proof. intros Hrow. rewrite /next /updated. destruct (accepts w x xs); [apply changed|done]. Qed.

  Definition iteration x y w out after :=
    exists h xs, row w x h xs /\ out = answer w x xs y /\ after = next w x h xs y.

  Lemma exact_iteration w x h xs y out after :
    row w x h xs ->
    iteration x y w out after <-> out = answer w x xs y /\ after = next w x h xs y.
  Proof.
    intros Hrow. split; last by intros; exists h,xs.
    intros (hdr & ys & Hy & Hrest). rewrite /row in Hrow,Hy.
    rewrite Hrow in Hy. by injection Hy as <- <-.
  Qed.

  Variable base : slice_model state Id Id.

  (* Other iterables still use the base relation. *)
  Definition script :=
    specialize table base (λ x y, if bool_decide (y = src)
      then iteration x y else prepare base x y).

  Definition domain x input := input = None \/ input = Some x \/ input = Some src.

  Lemma source_case w x h xs :
    safe cfg w -> row w x h xs ->
    prediction cfg space script w x (Some src)
      (answer w x xs src) (next w x h xs src).
  Proof.
    intros Hsafe Hrow out after.
    have Hne : x ≠ src by intros ->; rewrite /row (source_opaque _ _ Hsafe) in Hrow.
    have Hopaque : exact_input cfg w src = None by rewrite /exact_input !source_unknown.
    rewrite (fallback cfg space script w x src out after Hne Hopaque).
    change ((if bool_decide (src = src) then iteration x src else prepare base x src)
       w out after -> out = answer w x xs src /\ after = next w x h xs src).
    rewrite bool_decide_true //. by apply (exact_iteration _ _ _ _ _ _ _ Hrow).
  Qed.
End Iterable.
