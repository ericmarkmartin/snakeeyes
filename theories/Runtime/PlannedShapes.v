From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage DictStorage
  ContainerAllocation ContainerPlan.

(* A successful plan is injective on identities. All of its payloads,
   including the intermediate records, survive to the final world. *)
Section Shapes.
  Context `{Countable Id}.
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Implicit Types (w next : state) (a b : allocation Id)
    (xs : list (allocation Id)) (x : Id).

  Lemma disjoint w xs next x :
    prepare w xs = Some next -> live (graph w) x -> x ∉ address <$> xs.
  Proof.
    revert w. induction xs as [|a xs IH]; intros w Hbuild Hlive; first by inversion 1.
    apply prepare_step in Hbuild as [[Hfree _] Hmore].
    rewrite /= elem_of_cons. intros [->|Hin].
    - destruct Hlive as [d Hd]. rewrite /object_at Hfree in Hd. discriminate.
    - exact (IH _ Hmore (install_live _ _ _ Hlive) Hin).
  Qed.

  Lemma distinct w xs next :
    prepare w xs = Some next -> NoDup (address <$> xs).
  Proof.
    revert w. induction xs as [|a xs IH]; intros w Hbuild; first by constructor.
    apply prepare_step in Hbuild as [_ Hmore]. apply NoDup_cons. split.
    - apply (disjoint _ _ _ _ Hmore). eexists. apply installed.
    - exact (IH _ Hmore).
  Qed.

  Definition recorded w a :=
    object_at (graph w) (address a) (descriptor a) /\
    match body a with
    | Rows xs => dictionaries w !! address a = Some (header a,xs)
    | Elements kind items => payloads (sequence_part w) !! address a =
        Some (header a,Published kind items)
    end.

  Lemma record_now w a : recorded (install w a) a.
  Proof.
    split; first apply installed.
    rewrite /install. destruct (body a); by rewrite /= lookup_insert_eq.
  Qed.

  Lemma retain_record w a b :
    recorded w a -> ready w b -> recorded (install w b) a.
  Proof.
    intros [Ha Hp] [Hfree _].
    have Hne : address b ≠ address a.
    { intros Heq. rewrite Heq in Hfree. rewrite /object_at Hfree in Ha. discriminate. }
    split.
    - by rewrite /object_at graph_install lookup_insert_ne.
    - rewrite /install. destruct (body b), (body a); by rewrite /= ?lookup_insert_ne.
  Qed.

  Lemma keep w xs next a :
    prepare w xs = Some next -> recorded w a -> recorded next a.
  Proof.
    revert w. induction xs as [|b xs IH]; intros w Hbuild Ha.
    - by injection Hbuild as ->.
    - apply prepare_step in Hbuild as [Hb Hmore]. apply (IH _ Hmore).
      by apply retain_record.
  Qed.

  Lemma prepared w xs next a :
    prepare w xs = Some next -> a ∈ xs -> recorded next a.
  Proof.
    revert w. induction xs as [|b xs IH]; intros w Hbuild Hin; first by inversion Hin.
    apply prepare_step in Hbuild as [_ Hmore]. apply elem_of_cons in Hin as [->|Hin].
    - apply (keep _ _ _ _ Hmore). apply record_now.
    - exact (IH _ Hmore Hin).
  Qed.

  Lemma payload w x c kind items :
    recorded w (Allocate x c (Elements kind items)) ->
    storage_contents kind (sequence_part w) x = Some items.
  Proof.
    intros [_ Hp]. simpl in Hp. rewrite /storage_contents Hp /= initialized_full.
    by destruct kind.
  Qed.
End Shapes.
