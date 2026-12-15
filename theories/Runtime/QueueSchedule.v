From Stdlib Require Import List ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed SequenceIterator
  ArrayResize HintExample ArrayDrainExample ArrayClient ArrayExecution ArrayOrder
  ArraySchedule ArrayAbort ArrayFailure.
Import ListNotations.

(* The input queue owns a root for every future yield. A failed
   conversion splits it into retained, released and unread occurrences.
   Successful conversion transfers the entire queue into storage. *)
Section Queue.
  Context {A : Type}.
  Variable f : failure.
  Variable n : Length.length_value maximum.
  Variable k : array_kind.
  Variable xs : list A.

  Definition installed := if blocks f Grow then firstn (slots k n) xs else xs.
  Definition excess := if blocks f Grow then skipn (slots k n) xs else [].
  Definition held := match f with Retire _ => installed | _ => [] end.
  Definition released :=
    (match f with Retire _ => [] | _ => installed end) ++ firstn 1 excess.
  Definition unread := tl excess.

  Lemma partition : xs = held ++ released ++ unread.
  Proof.
    have Hsplit : installed ++ excess = xs.
    { rewrite /installed /excess. destruct (blocks f Grow); [apply firstn_skipn|apply app_nil_r]. }
    have Htail : firstn 1 excess ++ unread = excess by rewrite /unread; destruct excess.
    rewrite /held /released.
    destruct f; rewrite -?app_assoc Htail /=; by rewrite Hsplit.
  Qed.

  Variable view : A -> obj.
  Local Notation input := (map view xs).

  Lemma held_view : withheld f n k input = map view held.
  Proof.
    rewrite /withheld /held /saved_prefix /installed.
    destruct f; try done. destruct (blocks _ _); [apply firstn_map|done].
  Qed.

  Lemma excess_view : uninstalled f n k input = map view excess.
  Proof.
    rewrite /uninstalled /excess. destruct (blocks f Grow); [apply skipn_map|done].
  Qed.

  (* The values can be projected through an arbitrary labeling,
     including a many-to-one labeling. Size and order alone determine
     the error and the disposition of the individual occurrences. *)
  Lemma failed_view e :
    forecast f n k (length xs) = Some e ->
    exists after,
      evaluate f n k (start input) = (Raised e,after) /\
      output after = None /\ kept after = map view held /\
      ArrayDrainExample.input after = map view unread /\
      drops (events after) = dropped (hd_error (map view excess)) e.
  Proof.
    intros H. destruct (initial_failure f n k input e ltac:(by rewrite length_map))
      as (after & Hrun & [Hout Hkept Hinput Hd]).
    exists after. by rewrite Hrun Hout Hkept held_view Hinput Hd excess_view tl_map.
  Qed.

  Lemma success_view :
    forecast f n k (length xs) = None ->
    exists y after,
      evaluate f n k (start input) = (Returned y,after) /\
      output after = Some (y,input) /\ kept after = input /\
      ArrayDrainExample.input after = [].
  Proof.
    intros Hforecast.
    have Hrun := evaluate_ok f n Source k (start input).
    have Hpred := exact_forecast f n k (start input).
    change (ArrayDrainExample.input (start input)) with input in Hpred.
    rewrite length_map Hforecast in Hpred.
    destruct (evaluate f n k (start input)) as [[y|e] after]; last discriminate.
    have Hstep : collect_iterator (ArrayClient.protocol f n) k Source (start input)
        (Returned y) after by apply Hrun.
    have [Hout [He Hret]] := ordered _ _ _ _ _ _ _ Hstep.
    exists y,after. by rewrite /kept Hout Hret /= app_nil_r.
  Qed.
End Queue.
