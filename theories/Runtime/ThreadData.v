From Stdlib Require Import List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects.
Require SnakeEyes.Runtime.Collections SnakeEyes.Runtime.SourceLine.
Import ListNotations.

Inductive state_slot (T I : Type) :=
| ThreadSlot (thread : T)
| InterpreterSlot (interpreter : I).
Arguments ThreadSlot {T I} _.
Arguments InterpreterSlot {T I} _.

Record state_dicts (W T I O E : Type) := StateDicts {
  collections : Collections.collection_model W O E;
  stored : W -> state_slot T I -> option O;
  install : state_slot T I -> O -> W -> W -> Prop;
  discard : E -> W -> W -> Prop
}.
Arguments StateDicts {W T I O E} _ _ _ _.
Arguments collections {W T I O E} _.
Arguments stored {W T I O E} _.
Arguments install {W T I O E} _.
Arguments discard {W T I O E} _.

Section Dictionaries.
  Context {W T I O E : Type}.
  Variable m : state_dicts W T I O E.
  Implicit Types (slot : state_slot T I) (w after : W) (obj : O) (out : option O).

  Definition allocate slot : effect W O E :=
    chain (Collections.dict_new_call (collections m)) (fun dict mid result after =>
      install m slot dict mid after /\ stored m after slot = Some dict /\
      Collections.exact_dict (collections m) after dict = true /\
      Collections.entries (collections m) after dict = Some [] /\ result = Returned dict).

  (* Failure to allocate a state dictionary is reported as absence.
     The allocation error has already been cleared on return. *)
  Definition get_dict slot w out after :=
    match stored m w slot with
    | Some obj => out = Some obj /\ after = w
    | None => SourceLine.quiet (discard m) (allocate slot) w out after
    end.

  Lemma get_existing slot w obj out after :
    stored m w slot = Some obj -> get_dict slot w out after -> out = Some obj /\ after = w.
  Proof. intros H. by rewrite /get_dict H. Qed.

  Lemma get_fresh slot w obj after :
    stored m w slot = None -> get_dict slot w (Some obj) after ->
    stored m after slot = Some obj /\ Collections.exact_dict (collections m) after obj = true /\
      Collections.entries (collections m) after obj = Some [].
  Proof.
    intros H. rewrite /get_dict H /SourceLine.quiet /allocate chain_returned.
    intros (dict & mid & _ & _ & Hin & Hdict & Hempty & [= ->]). done.
  Qed.

  Lemma get_failed slot w after :
    get_dict slot w None after ->
    stored m w slot = None /\ exists e mid,
      Collections.dict_new_call (collections m) w (Raised e) mid /\ discard m e mid after.
  Proof.
    rewrite /get_dict. destruct (stored m w slot); first by intros [H _].
    intros (e & mid & Hfail & Hclear). split; first done.
    rewrite /allocate chain_raised in Hfail.
    destruct Hfail as [Hfail|(dict & created & _ & _ & _ & _ & _ & Hbad)]; last discriminate.
    by exists e, mid.
  Qed.

  Lemma get_again slot w obj after out final :
    get_dict slot w (Some obj) after -> get_dict slot after out final ->
    out = Some obj /\ final = after.
  Proof.
    intros Hread. apply get_existing.
    destruct (stored m w slot) as [other|] eqn:Hslot.
    - destruct (get_existing _ _ _ _ _ Hslot Hread) as [[= ->] ->]. done.
    - exact (proj1 (get_fresh _ _ _ _ Hslot Hread)).
  Qed.
End Dictionaries.
