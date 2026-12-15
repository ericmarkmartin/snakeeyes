From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Result Indexed Slices SequenceStorage
  RootDrain SequenceSplice GraphCollection GraphCollectionAPI GraphList GraphSplice
  SplicePreparation.

Section Evaluation.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Local Notation state := (queue_state Id).
  Local Notation entries := (api_result (list Id) Id).
  Local Notation status := (api_result unit Id).
  Variable base : slice_model state Id Id.
  Local Notation m := (GraphSplice.model cfg space base).
  Implicit Types (w mid after : state) (x : Id) (h : sequence_header Id)
    (xs : list Id) (input : option Id) (selected : entries)
    (i j : Z) (rs : gmultiset Id) (out : status).

  Definition prediction w x input selected mid :=
    forall result after, prepare_items m x input w result after ->
      result = selected /\ after = mid.

  Lemma fast_prediction w x h xs input selected :
    row w x h xs -> fast cfg space w x xs input = Some selected ->
    prediction w x input selected w.
  Proof.
    intros Hrow. destruct input as [y|]; last by intros [= <-] result after.
    rewrite /fast. destruct (decide (x = y)) as [<-|Hne].
    - rewrite bool_decide_true //. intros [= <-] result after.
      by apply (own_snapshot cfg space base w x h xs result after Hrow).
    - rewrite bool_decide_false //. destruct (exact_input cfg w y) as [ys|] eqn:Hy;
        last discriminate.
      intros [= <-] result after. by apply (direct cfg space base w x y ys _ _ Hne Hy).
  Qed.

  Variable step : gmultiset Id -> Id -> state -> state.
  Definition transition rs x w after := after = step rs x w.

  (* The evidence for the conversion determines the current header
     and elements. A failed conversion or refused allocation skips
     every displaced-item release. *)
  Definition evaluate rs x h xs i j selected mid : status * state :=
    match selected with
    | Raised e => (Raised e,mid)
    | Returned ys =>
        match install cfg space mid x h xs i j ys with
        | (Raised e,w) => (Raised e,w)
        | (Returned saved,w) => (Returned tt,RootDrain.execute step rs saved w)
        end
    end.

  Lemma calculated rs w x h xs i j input selected mid out after :
    prediction w x input selected mid -> row mid x h xs ->
    history cfg space base transition w rs x i j input out after ->
      (out,after) = evaluate rs x h xs i j selected mid.
  Proof.
    intros Hpredict Hrow [(e & Hprepare & ->)|
      (ys & seen & hdr & current & Hprepare & Hcur & _ & _ & Htrace)].
    - destruct (Hpredict _ _ Hprepare) as [<- ->]. done.
    - destruct (Hpredict _ _ Hprepare) as [<- ->].
      rewrite /row in Hrow,Hcur. rewrite Hrow in Hcur. injection Hcur as <- <-.
      rewrite /evaluate /install. rewrite /trace in Htrace.
      destruct (fits cfg space mid x xs i j ys); last by destruct Htrace as [-> ->].
      destruct Htrace as [-> [_ Hdrain]].
      by apply (RootDrain.exact transition step _ _ _ _ (λ _ _ _ _, iff_refl _)) in Hdrain;
        rewrite Hdrain.
  Qed.

  Lemma allocation_refused rs w x h xs i j ys :
    fits cfg space w x xs i j ys = false ->
    evaluate rs x h xs i j (Returned ys) w = (Raised (memory cfg),w).
  Proof. intros Hno. by rewrite /evaluate /install Hno. Qed.

  Lemma no_cleanup rs w x h xs i j ys :
    fits cfg space w x xs i j ys = true -> segment xs i j = [] ->
    evaluate rs x h xs i j (Returned ys) w =
      (Returned tt,edit w x h (splice xs i j ys)).
  Proof. intros Hyes Hempty. by rewrite /evaluate /install Hyes Hempty. Qed.
End Evaluation.
