From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.

Section Slots.
  Context {O V : Type}.
  Variable encode : O -> V.

  (* A missing write keeps the old word, which need not denote a
     live object or even contain an initialized pointer. *)
  Fixpoint patch (old : list V) (changes : list (option O)) {struct changes} : list V :=
    match changes, old with
    | Some obj :: more, _ :: vs => encode obj :: patch vs more
    | None :: more, v :: vs => v :: patch vs more
    | _, _ => old
    end.

  Lemma patch_length old changes : length (patch old changes) = length old.
  Proof.
    revert old. induction changes as [|[x|] rest IH]; intros [|v vs]; simpl; by rewrite ?IH.
  Qed.

  Lemma patch_received old changes i x :
    length changes <= length old -> changes !! i = Some (Some x) ->
    patch old changes !! i = Some (encode x).
  Proof.
    revert old i. induction changes as [|[y|] rest IH]; intros [|v vs] [|i] Hlen H;
      simpl in *; try done; try lia.
    all: first [by injection H as -> | apply IH; [lia|done]].
  Qed.

  Lemma patch_skipped old changes i :
    changes !! i = None ∨ changes !! i = Some None ->
    patch old changes !! i = old !! i.
  Proof.
    revert old i. induction changes as [|[x|] rest IH]; intros [|v vs] [|i] H;
      simpl in *; try done; try by apply IH.
    by destruct H.
  Qed.

  Lemma patch_prefix old xs :
    length xs <= length old ->
    patch old (Some <$> xs) = (encode <$> xs) ++ drop (length xs) old.
  Proof.
    revert old. induction xs as [|x xs IH]; intros [|v vs] H; simpl in *; try done; try lia.
    f_equal. apply IH. lia.
  Qed.
End Slots.

Lemma map_patch {O V U : Type} (f : V -> U) (encode : O -> V) old changes :
  f <$> patch encode old changes = patch (λ obj, f (encode obj)) (f <$> old) changes.
Proof.
  revert old. induction changes as [|[x|] rest IH]; intros [|v vs]; simpl; try done; f_equal; apply IH.
Qed.

Lemma written_objects {O} (xs : list O) : omap id (Some <$> xs) = xs.
Proof. induction xs as [|x xs IH]; first done. simpl. f_equal. exact IH. Qed.
