From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Floating DoubleConversion
  FloatWords FloatToken FloatInput DecimalChars DecimalSurface.

Record float_input (W O E D R : Type) := FloatInput {
  scalar : scalar_input W O E D R;
  surface_of : W -> O -> surface;
  prepare_text : O -> text -> effect W O E;
  drop_text : O -> option E -> W -> W -> Prop;
  from_buffer : O -> effect W O E
}.
Arguments FloatInput {W O E D R} _ _ _ _ _.
Arguments scalar {W O E D R} _.
Arguments surface_of {W O E D R} _.
Arguments prepare_text {W O E D R} _.
Arguments drop_text {W O E D R} _.
Arguments from_buffer {W O E D R} _.

Section Input.
  Context {W O E D R : Type}.
  Variable m : float_input W O E D R.
  Local Notation q := (scalar m).
  Local Notation fp := (floats (numbers q)).
  Local Notation prepare := (prepare_ascii (prepare_text m)).
  Local Notation read := (float_bytes q).
  Local Notation drop := (drop_text m).

  (* Even when the ASCII temporary is the source itself it remains
     rooted through the diagnostic and successful boxing paths. *)
  Definition parse_surface x k : effect W O E :=
    match k with
    | Binary data => read x data
    | Characters ascii s => chain (prepare x ascii s)
        (fun tmp => cleanup drop tmp (read x (digits ascii s)))
    | Exporter => from_buffer m x
    end.

  Definition read_float x : effect W O E := fun w => parse_surface x (surface_of m w x) w.

  Definition stage x w (tmp : option O) ready :=
    match surface_of m w x, tmp with
    | Binary _, None => ready = w
    | Characters ascii s, Some t => prepare x ascii s w (Returned t) ready
    | _,_ => False
    end.
  Definition discard (tmp : option O) err w after :=
    match tmp with None => after = w | Some t => drop t err w after end.

  Theorem sized_success x w ascii data y after :
    shape (surface_of m w x) = Some (ascii,data) ->
    read_float x w (Returned y) after <->
    exists tmp ready mid, stage x w tmp ready /\
      read x (digits ascii data) ready (Returned y) mid /\ discard tmp None mid after.
  Proof.
    rewrite /read_float /stage. destruct (surface_of m w x) as [a s|s|]; last done.
    - intros [= -> ->]. cbn [parse_surface]. rewrite chain_returned. split.
      + intros (t & ready & Hp & mid & Hr & Hd). by exists (Some t),ready,mid.
      + intros ([t|] & ready & mid & Hp & Hr & Hd); last done.
        exists t,ready. split; first done. by exists mid.
    - intros [= <- ->]. split.
      + intros H. by exists None,w,after.
      + intros ([t|] & ready & mid & Hp & Hr & Hd); first done.
        cbn [discard] in Hd. by subst.
  Qed.

  Theorem complete x w ascii data y after :
    shape (surface_of m w x) = Some (ascii,data) ->
    read_float x w (Returned y) after ->
    ~ In 0%Z data /\ length (digits ascii data) = length data /\
      exists d, spelling (numbers q) (digits ascii data) d.
  Proof.
    intros Hk H. apply (sized_success _ _ _ _ _ _ Hk) in H as (tmp & ready & mid & _ & Hr & _).
    apply bytes_returned in Hr as (d & Hspell & _).
    destruct (spelling_complete _ _ _ _ Hspell) as [Hz Hlen]. split; first done.
    split; first done. by exists d.
  Qed.

  Lemma ascii_source x w s out after :
    surface_of m w x = Characters true s ->
    read_float x w out after <-> cleanup drop x (read x s) w out after.
  Proof.
    intros Hv. rewrite /read_float Hv. split.
    - intros ([tmp|e] & ready & H & Hnext); last by destruct H as [Hbad _].
      by destruct H as [[= ->] ->].
    - intros H. by exists (Returned x),w.
  Qed.

  Definition text_stable := forall y d tmp w after,
    float_payload fp w y = Some d -> drop tmp None w after ->
    float_payload fp after y = Some d.

  Lemma sized_payload x w ascii data y after :
    stable q -> text_stable -> shape (surface_of m w x) = Some (ascii,data) ->
    read_float x w (Returned y) after ->
    exists d, spelling (numbers q) (digits ascii data) d /\ float_payload fp after y = Some d.
  Proof.
    intros Hfree Hd Hk H. apply (sized_success _ _ _ _ _ _ Hk) in H
      as (tmp & ready & mid & _ & Hr & Hdrop).
    destruct (bytes_payload q _ _ _ _ _ Hfree Hr) as (d & Hspell & Hpayload).
    exists d. split; first done. destruct tmp as [t|].
    - exact (Hd _ _ _ _ _ Hpayload Hdrop).
    - cbn [discard] in Hdrop. by subst.
  Qed.

  Lemma sized_known x w ascii data d y after :
    stable q -> text_stable -> shape (surface_of m w x) = Some (ascii,data) ->
    spelling (numbers q) (digits ascii data) d ->
    read_float x w (Returned y) after -> float_payload fp after y = Some d.
  Proof.
    intros Hfree Hd Hk [_ [_ [_ [_ Hval]]]] H.
    destruct (sized_payload _ _ _ _ _ _ Hfree Hd Hk H)
      as (other & [_ [_ [_ [_ Hother]]]] & Hpayload). congruence.
  Qed.

  Definition buffer_values := forall x w y after,
    surface_of m w x = Exporter -> from_buffer m x w (Returned y) after ->
    exists d, float_payload fp after y = Some d.

  Definition covered := forall x w out after,
    read_float x w out after -> Floating.parse fp x w out after.

  Theorem projects_parse :
    stable q -> text_stable -> buffer_values -> covered ->
    forall x w out after, read_float x w out after -> parse_call fp x w out after.
  Proof.
    intros Hfree Hd Hbuffer Hcover x w out after H.
    split; first by apply Hcover. destruct out as [y|e]; last done.
    destruct (shape (surface_of m w x)) as [[ascii data]|] eqn:Hk.
    - destruct (sized_payload _ _ _ _ _ _ Hfree Hd Hk H) as (d & _ & Hvalue). by exists d.
    - rewrite /read_float in H. destruct (surface_of m w x) eqn:Hv; try done.
      exact (Hbuffer _ _ _ _ Hv H).
  Qed.
End Input.
