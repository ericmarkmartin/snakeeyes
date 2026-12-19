From SnakeEyes.Runtime Require Import Errors ExceptionFields.

(* The getter takes a strong reference. Sampling before release can keep
   the sampled tuple alive across a callback that removes it from the field. *)
Inductive read_order := BeforeDrop | AfterDrop.

Definition sample {W : Type} order (mid final : W) :=
  match order with BeforeDrop => mid | AfterDrop => final end.

Section Arguments.
  Context {W O E : Type}.
  Variable m : field_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition swap order e value w err answer final :=
    exists mid, replace m Args e (Some value) w err mid /\
      release (args m w e) err mid final /\
      answer = args m (sample order mid final) e.

  (* Only require the receiver to be recognized at the actual second get.
     In particular, a read before the drop cannot depend on termination
     of a later destructor. *)
  Definition readable order x e value w err :=
    forall mid, replace m Args e (Some value) w err mid ->
      match order with
      | BeforeDrop => instance_of (view m) mid x = Some e
      | AfterDrop => forall final, release (args m w e) err mid final ->
          instance_of (view m) final x = Some e
      end.

  Lemma observed_after e value w err answer final :
    swap AfterDrop e value w err answer final ->
    answer = args m final e.
  Proof. intros (mid & _ & _ & H). exact H. Qed.

  Lemma observed_before e value w err answer final :
    (forall mid, replace m Args e (Some value) w err mid -> args m mid e = value) ->
    swap BeforeDrop e value w err answer final -> answer = value.
  Proof. intros Hset (mid & Hmid & _ & ->). exact (Hset mid Hmid). Qed.

  Lemma observed_stable order e value w err answer final :
    (forall mid, replace m Args e (Some value) w err mid ->
       release (args m w e) err mid final -> args m mid e = args m final e) ->
    swap order e value w err answer final -> answer = args m final e.
  Proof.
    intros H (mid & Hset & Hdrop & ->).
    destruct order; [exact (H mid Hset Hdrop)|reflexivity].
  Qed.
End Arguments.
