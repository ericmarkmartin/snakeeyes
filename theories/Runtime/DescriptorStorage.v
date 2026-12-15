From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Objects ObjectTable Names
  DescriptorDefs Descriptors.

Inductive payload (Id Fn C : Type) :=
| Declared (d : descriptor Id Fn C)
| Wrapper (slot self : Id).
Arguments Declared {Id Fn C} _.
Arguments Wrapper {Id Fn C} _ _.

Definition edges {Id Fn C} (data : payload Id Fn C) :=
  match data with
  | Declared d => [owner d; interned_name d]
  | Wrapper x obj => [x;obj]
  end.

Section Storage.
  Context {Fn C E : Type} `{Countable Id}.
  Local Notation Data := (payload Id Fn C).
  Local Notation W := (table_world Id Data).
  Variable class_of : Data -> Id.

  Definition describe (data : Data) :=
    ObjectRecord (class_of data) Ordinary ∅ (edges data).

  Definition descriptor_at (w : W) x :=
    match rows w !! x with Some (Declared d) => Some d | _ => None end.
  Definition wrapper_at (w : W) x :=
    match rows w !! x with Some (Wrapper d obj) => Some (d,obj) | _ => None end.

  Definition install x data (w after : W) :=
    table_heap w !! x = None /\ record_valid (table_heap w) (describe data) /\
      after = install_row describe w x data.

  (* A reservation is private until publication. The decoder can add
     its own rows before this step. No heap equality across decoding is
     required. Inserting the descriptor preserves its name's payload. *)
  Variable m : descriptor_model W Id Fn C E.
  Record publication := {
    view_agrees : known m = descriptor_at;
    can_publish : forall x row w after, install x (Declared row) w after ->
      publish m x row w after;
    name_preserved : forall x row w after, install x (Declared row) w after ->
      utf8_payload (names m) w (interned_name row) (declaration_name (body row)) ->
      utf8_payload (names m) after (interned_name row) (declaration_name (body row))
  }.

  Lemma installed_descriptor cls d x name u v w after :
    publication -> validate d = None -> reserve m cls d u (Returned x) v ->
    decode_name (names m) Intern (declaration_name d) v (Returned name) w ->
    install x (Declared (Descriptor cls name d)) w after ->
    create m cls d u (Returned x) after.
  Proof.
    intros [Hview Hpublish Hutf] Hval Hreserve Hname Hinst.
    rewrite /create Hval chain_returned. exists x, v. split; first done.
    exists (Returned name), w. split; first done. split; first done.
    split; first by apply Hpublish. split.
    - destruct Hinst as [_ [_ ->]]. by rewrite Hview /descriptor_at /= lookup_insert_eq.
    - exact (Hutf _ _ _ _ Hinst (proj2 Hname)).
  Qed.

  Record wrapping := {
    wrapped_agrees : wrapped m = wrapper_at;
    can_wrap : forall x obj y w after, install y (Wrapper x obj) w after ->
      wrapper_input m w x obj -> wrap m x obj w (Returned y) after
  }.

  Lemma installed_wrapper x obj y w after :
    wrapping -> wrapper_input m w x obj ->
    install y (Wrapper x obj) w after -> new_wrapper m x obj w (Returned y) after.
  Proof.
    intros [Hview Hwrap] Hok Hinst. split; first by apply Hwrap.
    destruct Hinst as [_ [_ ->]]. by rewrite Hview /wrapper_at /= lookup_insert_eq.
  Qed.
End Storage.
