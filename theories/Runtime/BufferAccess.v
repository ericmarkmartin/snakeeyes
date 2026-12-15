From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferExports.
Local Open Scope Z_scope.

Definition write_request (flags : Z) := Z.testbit flags 0.
Definition need_format (flags : Z) := Z.testbit flags 2.
Definition need_shape (flags : Z) := Z.testbit flags 3.
Definition need_strides (flags : Z) := need_shape flags && Z.testbit flags 4.
Definition need_c (flags : Z) := need_strides flags && Z.testbit flags 5.
Definition need_f (flags : Z) := need_strides flags && Z.testbit flags 6.
Definition need_any (flags : Z) := need_strides flags && Z.testbit flags 7.
Definition allow_indirect (flags : Z) := need_strides flags && Z.testbit flags 8.

(* PyBUF_READ and PyBUF_WRITE are access modes for other entry points.
   The test is exact. PyBUF_FULL_RO shares the READ bit. *)
Definition bad_flags (flags : Z) := (flags =? 256) || (flags =? 512).

Record buffer (B : Type) := Buffer {
  base_id : B;
  layout : geometry;
  readonly : bool;
  format_bytes : option (list Z)
}.
Arguments Buffer {B} _ _ _ _.
Arguments base_id {B} _.
Arguments layout {B} _.
Arguments readonly {B} _.
Arguments format_bytes {B} _.

Record issued (T O B : Type) := Issued {
  ticket_id : T;
  provider : O;
  contents : buffer B
}.
Arguments Issued {T O B} _ _ _.
Arguments ticket_id {T O B} _.
Arguments provider {T O B} _.
Arguments contents {T O B} _.

Definition registration {T O B} (i : issued T O B) :=
  let b := contents i in
  ExportView (provider i) (base_id b) (byte_count (layout b)) (negb (readonly b)).

Definition present {A} (o : option A) := match o with Some _ => true | None => false end.

Definition satisfies {B} (flags : Z) (b : buffer B) :=
  let g := layout b in
  valid_geometry g /\ (dimensions g <= 64)%nat /\
  (write_request flags = true -> readonly b = false) /\
  present (format_bytes b) = need_format flags /\
  (dimensions g <> 0%nat ->
    present (shape g) = need_shape flags /\ present (strides g) = need_strides flags) /\
  (allow_indirect flags = false -> suboffsets g = None) /\
  (need_c flags = true -> contiguous c_order g = true) /\
  (need_f flags = true -> contiguous f_order g = true) /\
  (need_any flags = true -> contiguous any_order g = true).

Definition byte_buffer {B} (base : B) (n : Z) (ro : bool) (flags : Z) :=
  Buffer base
    (Geometry n 1 1 (if need_shape flags then Some [n] else None)
       (if need_strides flags then Some [1] else None) None)
    ro (if need_format flags then Some [66] else None).

Lemma byte_layout {B} (base : B) n ro flags :
  0 <= n -> (write_request flags = true -> ro = false) ->
  satisfies flags (byte_buffer base n ro flags).
Proof.
  intros Hn Hro. unfold satisfies, byte_buffer. cbn [layout readonly format_bytes].
  unfold need_c, need_f, need_any, need_strides.
  destruct (need_shape flags), (Z.testbit flags 4), (need_format flags);
    cbn [andb]; unfold valid_geometry; cbn [shape strides suboffsets dimensions byte_count
      item_bytes count fold_right present]; repeat split; try done; try lia;
      try (constructor; [done|constructor]);
      try (intros H; discriminate); try (intros H; reflexivity).
  all: intros _; unfold contiguous, in_order; simpl;
       destruct (n =? 0), (n <=? 1); reflexivity.
Qed.

Inductive buffer_error := BadFlags | ReadOnly | NoBuffer.

Definition fill_info {W E} (fail : buffer_error -> W -> E -> W -> Prop)
    (ro : bool) (flags : Z) : effect W unit E :=
  if bad_flags flags then reject (fail BadFlags)
  else if write_request flags && ro then reject (fail ReadOnly)
  else succeed tt.

Lemma fill_success {W E} (fail : buffer_error -> W -> E -> W -> Prop) ro flags w after :
  fill_info fail ro flags w (Returned tt) after <->
  bad_flags flags = false /\ (write_request flags = true -> ro = false) /\ after = w.
Proof.
  unfold fill_info, reject, succeed.
  destruct (bad_flags flags), (write_request flags), ro; simpl;
    split; intros H; intuition congruence || (destruct H as [e [He _]]; discriminate).
Qed.

(* The slot can redirect the request, e.g. to a wrapper created for a
   Python __buffer__ result. The owner for release comes from the view. *)
Record access_model (W O B K T E : Type) := AccessModel {
  get_slot : W -> O -> option K;
  get_effect : K -> O -> Z -> effect W (issued T O B) E;
  buffer_failure : buffer_error -> W -> E -> W -> Prop;
  release_slot : W -> O -> option K;
  release_effect : K -> issued T O B -> option E -> W -> W -> Prop;
  release_owner : O -> option E -> W -> W -> Prop
}.
Arguments get_slot {W O B K T E} _.
Arguments get_effect {W O B K T E} _.
Arguments buffer_failure {W O B K T E} _.
Arguments release_slot {W O B K T E} _.
Arguments release_effect {W O B K T E} _.
Arguments release_owner {W O B K T E} _.

Section Access.
  Context {W O B K T E : Type}.
  Variable m : access_model W O B K T E.

  Definition acquire x flags : effect W (issued T O B) E :=
    fun w out after =>
      (if bad_flags flags then reject (buffer_failure m BadFlags) w out after
       else match get_slot m w x with
            | None => reject (buffer_failure m NoBuffer) w out after
            | Some slot => get_effect m slot x flags w out after
            end) /\
      match out with
      | Returned i => satisfies flags (contents i)
      | Raised _ => True
      end.

  Definition release_hook (i : issued T O B) err w mid :=
    match release_slot m w (provider i) with
    | None => mid = w
    | Some slot => release_effect m slot i err w mid
    end.

  (* The descriptor still owns its reference during the optional
     callback. The binding clears obj before dropping this reference. *)
  Definition release i err w after :=
    exists mid, release_hook i err w mid /\ release_owner m (provider i) err mid after.

  Definition size_during_export x : effect W Z E :=
    chain (acquire x 0) (fun i =>
      cleanup release i (succeed (byte_count (layout (contents i))))).

  Lemma size_success x w n after :
    size_during_export x w (Returned n) after <->
    exists i mid, acquire x 0 w (Returned i) mid /\
      n = export_length (registration i) /\ release i None mid after.
  Proof.
    unfold size_during_export. rewrite chain_returned. split.
    - intros (i & mid & Hget & u & [He ->] & Hrel).
      injection He as He. exists i,mid. auto.
    - intros (i & mid & Hget & -> & Hrel). exists i,mid. split; first done.
      exists mid. split; [split; reflexivity|done].
  Qed.

  Lemma size_failure x w e after :
    size_during_export x w (Raised e) after <-> acquire x 0 w (Raised e) after.
  Proof.
    unfold size_during_export. rewrite chain_raised. split; [|by left].
    intros [H|(i & mid & _ & u & [He _] & _)]; [exact H|discriminate].
  Qed.

  Lemma acquired x flags w i after :
    acquire x flags w (Returned i) after ->
    bad_flags flags = false /\
    (exists slot, get_slot m w x = Some slot /\
       get_effect m slot x flags w (Returned i) after) /\
    allows_request (write_request flags) (registration i).
  Proof.
    intros [Hslot [[Hlen _] [_ [Hwrite _]]]].
    destruct (bad_flags flags); [destruct Hslot as [? [He _]]; discriminate|].
    destruct (get_slot m w x) as [k|]; last (destruct Hslot as [? [He _]]; discriminate).
    split; [done|]. split; [by exists k|]. split; first done.
    intros Hflag. unfold registration. simpl. by rewrite Hwrite.
  Qed.

  Lemma simple_contiguous x w i after :
    acquire x 0 w (Returned i) after ->
    contiguous c_order (layout (contents i)) = true.
  Proof.
    intros [_ [[_ [_ Hg]] [_ [_ [_ [Haxes [Hsub _]]]]]]].
    specialize (Hsub eq_refl). unfold contiguous. rewrite Hsub.
    set (g := layout (contents i)) in *.
    assert (Hsteps : strides g = None).
    { destruct (shape g) as [axes|].
      - destruct Hg as [_ [Hd _]]. destruct (Haxes Hd) as [_ Hs].
        destruct (strides g); [discriminate|reflexivity].
      - exact (proj1 Hg). }
    change (in_order c_order g = true). unfold in_order. rewrite Hsteps.
    destruct (byte_count g =? 0); reflexivity.
  Qed.
End Access.
