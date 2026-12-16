From Stdlib Require Import Lia ssreflect PeanoNat.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects FrameControl.

(* Taking the top argc+1 elements and reversing them recovers the
   callable first, followed by the actual arguments in source order.
   A short stack or an unboxed scalar cannot issue a request. *)
Definition decode_request {Id} (argc : nat) (stack : list (datum Id)) :=
  match decide (S argc <= length stack) with
  | left _ =>
    match as_objects (rev (take (S argc) stack)) with
    | Some (f :: xs) => Some (f,xs,drop (S argc) stack)
    | _ => None
    end
  | right _ => None
  end.

Lemma object_values_iff {Id} (vs : list (datum Id)) xs :
  as_objects vs = Some xs <-> vs = ObjectValue <$> xs.
Proof.
  induction vs as [|[x|n] vs IH] in xs |- *.
  - by destruct xs; simpl; naive_solver.
  - cbn [as_objects]. split.
    + intros H. destruct (as_objects vs) as [ys|] eqn:Hvs; last done.
      injection H as <-. rewrite fmap_cons. f_equal. by apply IH.
    + destruct xs as [|y ys]; first done. rewrite fmap_cons. intros [= -> Hvs].
      by rewrite (proj2 (IH ys) Hvs).
  - split; first done. by destruct xs.
Qed.

Lemma operands_decoded {Id} (f : Id) xs rest :
  decode_request (length xs) (request_operands f xs rest) = Some (f,xs,rest).
Proof.
  have Hn : S (length xs) = length (rev (ObjectValue <$> (f :: xs)))
    by rewrite length_rev length_fmap.
  rewrite /decode_request /request_operands Hn decide_True; last by rewrite length_app; lia.
  rewrite take_app_length drop_app_length rev_involutive.
  by rewrite (proj2 (object_values_iff _ (f :: xs)) eq_refl).
Qed.

Lemma decoded_operands {Id} n (stack : list (datum Id)) f xs rest :
  decode_request n stack = Some (f,xs,rest) ->
  n = length xs ∧ stack = request_operands f xs rest.
Proof.
  rewrite /decode_request. case_decide as Hlen; last done.
  destruct (as_objects _) as [[|g ys]|] eqn:Hargs; try done.
  intros [= <- <- <-]. apply object_values_iff in Hargs.
  split.
  - have Hn := f_equal (@length _) Hargs.
    rewrite length_rev length_take length_fmap (Nat.min_l _ _ Hlen) /= in Hn. lia.
  - by rewrite /request_operands -Hargs rev_involutive take_drop.
Qed.

Lemma request_effect {W Id} (api : expression_runtime W Id) table inputs argc stack :
  instruction_effect api table inputs (InvokeObject argc) stack =
    match decode_request argc stack with
    | Some (f,xs,_) => lift_value ObjectValue (call_object api f xs)
    | None => impossible_effect
    end.
Proof.
  rewrite /instruction_effect /decode_request. cbn [arity]. case_decide; last done.
  destruct (rev _) as [|[f|n] args]; try done.
  cbn [perform call_effect as_objects]. by destruct (as_objects args).
Qed.

Lemma request_resume {Id} (f : Id) xs rest code table inputs out :
  resume_frame (FrameSave table inputs rest code) out =
    FrameCode table inputs
      (expression_next (request_operands f xs rest) (InvokeObject (length xs)) code
        (tagged_exit ObjectValue out)).
Proof.
  destruct out as [x|e]; last done.
  have Hn : S (length xs) = length (rev (ObjectValue <$> (f :: xs)))
    by rewrite length_rev length_fmap.
  cbn [expression_next tagged_exit arity]. by rewrite /request_operands Hn drop_app_length.
Qed.
