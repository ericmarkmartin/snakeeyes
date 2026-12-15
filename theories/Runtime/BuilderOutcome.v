From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage TupleView.

(* Consequences of the generic contracts. These laws also apply when
   releasing an item runs arbitrary code and changes the world. *)
Section Fill.
  Context {W O E : Type}.
  Variable model : construction_model W O E.

  Lemma fill_bad_index family x slots n y w updated out after :
    at_index slots n = None ->
    fill model family x slots n y w updated out after ->
    updated = slots ∧ ∃ why e mid, out = Raised e ∧ slot_error family slots why ∧
      release_item (arrays model) y w mid ∧ build_error model why mid e after.
  Proof.
    intros Hmiss Hfill. inversion Hfill as [old mid last Hi|why e last _ Hwhy Hreject]; subst.
    - congruence.
    - destruct Hreject as (mid & Hdrop & Hfailure). split; first done. by exists why, e, mid.
  Qed.

  Lemma fill_displaced family x slots n y old w updated out after :
    at_index slots n = Some (Some old) ->
    fill model family x slots n y w updated out after ->
    out = Returned tt ∧ updated = replace_at slots n (Some y) ∧ ∃ mid,
      install model family x updated w mid ∧ release_item (arrays model) old mid after.
  Proof.
    intros Hslot Hfill.
    inversion Hfill as [prior mid last Hi Hinstall Hdrop|why e last Hi]; subst; last congruence.
    rewrite Hslot in Hi. injection Hi as <-. split; first done. split; first done. by exists mid.
  Qed.
End Fill.

Section Storage.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Local Notation model := (storage_construction effects).

  Definition built_slot family y x after :=
    let header := fresh_header effects family in
    let phase := PrivateSlots family [Some y] in
    payloads after !! x = Some (header,phase) ∧
    object_at (sequence_heap after) x (sequence_record header phase) ∧
    live (sequence_heap after) y ∧
    contents (arrays model) family after x = Some [y].

  Lemma singleton_success family y w x after :
    singleton_build model family y w (Returned x) after ->
    sequence_heap w !! x = None ∧ built_slot family y x after.
  Proof.
    intros (mid & Hcreate & Hwrite & Hcontents).
    inversion Hcreate as [obj last _ Hallocated| |]; subst.
    destruct Hallocated as (Hfresh & _ & ->).
    destruct Hwrite as (header & prior & Hrow & _ & Hlive & Hafter).
    rewrite /= lookup_insert_eq in Hrow. injection Hrow as <- <-. subst after.
    split; first done. rewrite /built_slot /=. split; first by rewrite lookup_insert_eq.
    split; first by rewrite /object_at /= lookup_insert_eq. split; last exact Hcontents.
    apply live_insert. apply Hlive. by rewrite /= elem_of_cons; left.
  Qed.

  Lemma singleton_tuple y w x after :
    singleton_build model TuplePayload y w (Returned x) after ->
    read_tuple (sequence_heap after) x = Some [y].
  Proof.
    intros Hbuild. destruct (singleton_success _ _ _ _ _ Hbuild) as (_ & _ & Hd & _).
    apply read_tuple_exact. eexists. split; [exact Hd|done].
  Qed.

  Lemma singleton_failure family y w e after :
    singleton_build model family y w (Raised e) after ->
    on_build_error effects AllocationFailed w e after.
  Proof.
    intros (mid & Hcreate & ->). inversion Hcreate; subst; [simpl in *; lia|done].
  Qed.
End Storage.
