From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop DictWalk.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictStorage SetStorage DictTransfer.

Section Dictionary.
  Context `{Countable Id}.
  Local Notation state := (set_world Id).
  Local Notation slots w := (dictionaries (mapping w)).
  Local Notation heap w := (sequence_heap (sequence_part (mapping w))).
  Implicit Types (w : state) (src x key : Id) (pos j : Z).

  Definition is_exact (cls : Id) w src :=
    match slots w !! src with
    | Some (h,_) => bool_decide (sequence_class h = cls)
    | None => false
    end.
  Definition physical w src := default [] (stored_cells (mapping w) src).

  Lemma populated w src h xs :
    slots w !! src = Some (h,xs) -> physical w src = xs.
  Proof. intros Hrow. by rewrite /physical /stored_cells Hrow. Qed.

  Lemma set_preserves_cells w x h p src :
    physical (put_set w x h p) src = physical w src.
  Proof. done. Qed.

  Context {Hash : Type}.
  Variable saved : state -> Id -> Z -> Id -> Hash.
  Definition view := DictionaryView physical saved.

  Lemma key_live w src pos j key h :
    heap_closed (heap w) -> dict_consistent (mapping w) ->
    next view w src pos = Some (j,key,h) -> live (heap w) key.
  Proof.
    intros Hheap Hd. rewrite /next /view /=.
    destruct (slots w !! src) as [[header xs]|] eqn:Hrow.
    - rewrite (populated _ _ _ _ Hrow).
      destruct (dict_next xs pos) as [[k [obj v]]|] eqn:Hread; last discriminate.
      intros [= -> -> _]. have Hmember := next_cell_member _ _ _ _ _ Hread.
      have Hlive := dictionary_refs_live _ _ _ _ Hheap (proj2 (Hd _ _ _ Hrow)).
      exact (Hlive _ (proj1 (pair_in_refs _ _ _ Hmember))).
    - rewrite /physical /stored_cells Hrow /dict_next.
      destruct (pos <? 0)%Z; first discriminate.
      by destruct (Z.to_nat pos).
  Qed.
End Dictionary.
