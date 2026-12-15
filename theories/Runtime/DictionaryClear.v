From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Objects Collections
  SequenceStorage DictWalk DictStorage.

(* Combined tables detach all rows before releasing the first reference.
   Each release sees the preceding one's edits. The public collection
   contract forgets the detached rows at the intermediate world. *)
Section Release.
  Context `{Countable Id}.
  Local Notation state := (dictionary_world Id).
  Variable release : Id -> option Id -> state -> state -> Prop.
  Implicit Types (w mid last : state) (x : Id).

  Definition remove x w mid := ∃ h xs,
    dictionaries w !! x = Some (h,xs) /\ mid = put_dictionary w x h [].

  Definition drained (_ : Id) mid last :=
    ∃ refs, release_all release refs None mid last.

  Definition trace x w last := ∃ h xs,
    dictionaries w !! x = Some (h,xs) /\
    release_all release (cell_refs xs) None (put_dictionary w x h []) last.

  Variable base : collection_model state Id Id.
  Definition model : collection_model state Id Id := {|
    arrays := arrays base;
    entries := stored_entries;
    exact_dict := exact_dict base;
    exact_array := exact_array base;
    materialize := materialize base;
    new_dict := new_dict base;
    detach := remove;
    drop_entries := drained;
    build_set := build_set base;
    set_elements := set_elements base
  |}.

  Lemma trace_clear x w last : trace x w last -> clear_dict model x w last.
  Proof.
    intros (h & xs & Hdict & Hdrop). exists (put_dictionary w x h []). split.
    - by exists h,xs.
    - split; first exact (updated_entries w x h []).
      by exists (cell_refs xs).
  Qed.
End Release.

Section Execution.
  Context `{Countable Id}.
  Local Notation state := (dictionary_world Id).
  Variable step : Id -> state -> state.
  Implicit Types (w last : state) (x : Id) (refs : list Id) (err : option Id).

  Definition action x err w last := last = step x w.
  Fixpoint drain refs w :=
    match refs with
    | [] => w
    | y :: rest => drain rest (step y w)
    end.

  Definition clear x w :=
    match dictionaries w !! x with
    | None => w
    | Some (h,xs) => drain (cell_refs xs) (put_dictionary w x h [])
    end.

  Lemma ordered refs w last err :
    release_all action refs err w last <-> last = drain refs w.
  Proof.
    revert w. induction refs as [|x rest IH]; intros w; first done.
    split.
    - intros (mid & -> & Hmore). by apply (IH (step x w)).
    - intros Hlast. exists (step x w). split; first done. by apply IH.
  Qed.

  Lemma trace_exact x w last rows :
    stored_entries w x = Some rows ->
    trace action x w last <-> last = clear x w.
  Proof.
    rewrite /trace /stored_entries /stored_cells /clear.
    destruct (dictionaries w !! x) as [[h xs]|]; last discriminate.
    intros _. split.
    - intros (hdr & cs & [= <- <-] & Hrelease). by apply (ordered _ _ _ None).
    - intros Hlast. exists h,xs. split; first done. by apply ordered.
  Qed.
End Execution.
