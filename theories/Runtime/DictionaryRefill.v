From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Objects Collections
  SequenceStorage DictWalk DictStorage.
From SnakeEyes.Runtime Require Import DictionaryClear.

(* A deterministic release policy for a receiver whose finalizer stores
   itself as both key and value on finding the target dictionary empty.
   [wake] describes the releases that actually run such code. *)
Section Actions.
  Context `{Countable Id}.
  Variable target : Id.
  Variable wake : Id -> bool.
  Local Notation state := (dictionary_world Id).
  Implicit Types (w : state) (y : Id) (xs : cells Id).

  Definition enabled y xs := wake y && bool_decide (xs = []).
  Definition refill y w h xs :=
    if enabled y xs then put_dictionary w target h [Some (y,y)] else w.
  Definition step y w :=
    match dictionaries w !! target with
    | Some (h,xs) => refill y w h xs
    | None => w
    end.

  Lemma current y w h xs :
    dictionaries w !! target = Some (h,xs) -> step y w = refill y w h xs.
  Proof. intros Htable. by rewrite /step Htable. Qed.

  Lemma unchanged y w h xs :
    dictionaries w !! target = Some (h,xs) -> xs ≠ [] -> step y w = w.
  Proof.
    intros Hrow Hnonempty. rewrite (current _ _ _ _ Hrow) /refill /enabled.
    by rewrite bool_decide_false // andb_false_r.
  Qed.

  Lemma empty y w h :
    step y (put_dictionary w target h []) =
      put_dictionary w target h (if wake y then [Some (y,y)] else []).
  Proof.
    rewrite /step /= lookup_insert_eq /refill /enabled. destruct (wake y); last done.
    by rewrite /put_dictionary /= !insert_insert_eq.
  Qed.

  Lemma filled refs y w h :
    drain step refs (put_dictionary w target h [Some (y,y)]) =
    put_dictionary w target h [Some (y,y)].
  Proof.
    induction refs as [|z refs IH]; first done. simpl.
    rewrite (unchanged z _ h [Some (y,y)]); try done.
    by rewrite /= lookup_insert_eq.
  Qed.

  (* The first active release observes the empty table. Later releases
     see the installed entry and leave it in place. *)
  Fixpoint first refs :=
    match refs with
    | [] => []
    | y :: rest => if wake y then [Some (y,y)] else first rest
    end.

  Lemma released refs w h :
    drain step refs (put_dictionary w target h []) =
      put_dictionary w target h (first refs).
  Proof.
    induction refs as [|y refs IH]; first done. simpl. rewrite empty.
    destruct (wake y); [apply filled|done].
  Qed.

  Lemma clear_result w h xs :
    dictionaries w !! target = Some (h,xs) ->
    clear step target w = put_dictionary w target h (first (cell_refs xs)).
  Proof. intros Hrow. rewrite /clear Hrow. apply released. Qed.
End Actions.
