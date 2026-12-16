From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Objects GraphEdit
  BufferLayout BufferExports BufferAccess BufferScope BufferService BufferSnapshot BufferScene.
Local Open Scope nat_scope.

Local Notation view := (issued unit nat unit).
Local Notation response := (api_result view nat).
Definition requested w := emit w Request.
Definition granted w := emit (requested w) Acquired.

Definition permitted w :=
  match policy w with Refused => false | _ => negb (opened w) end.

Definition get x w : response * scene :=
  if Nat.eqb x source && permitted w then (Returned (descriptor w), granted w)
  else (Raised acquisition_error, requested w).

Definition interface : access_model scene nat unit unit unit nat := {|
  get_slot := λ _ x, if Nat.eqb x source then Some tt else None;
  get_effect := λ _ x _ w out after, out = (get x w).1 ∧ after = (get x w).2;
  buffer_failure := λ _ w e after, e = acquisition_error ∧ after = requested w;
  release_slot := λ _ x, if Nat.eqb x proxy then Some tt else None;
  release_effect := λ _ _ err w mid, mid = released w err;
  release_owner := λ _ _ mid after, after = emit mid Closed
|}.

Definition canonical (i : view) :=
  i = Issued tt proxy (byte_buffer tt (export_length (registration i)) false 0).

Definition open_service := opens heap table interface canonical get.
Definition close_service := closes heap table interface canonical (λ _, finish).
Definition image w (_ : view) := Some (visible w).

Lemma acquire_exact x w :
  effect_at (acquire interface x 0) w (get x w).1 (get x w).2.
Proof.
  intros out after. unfold acquire. cbn [bad_flags interface get_slot get_effect buffer_failure].
  unfold get. destruct (Nat.eqb x source) eqn:Hx; cbn [andb].
  - destruct (permitted w); split; try by intros [H _].
    + intros [-> ->]. split; first done. apply descriptor_valid.
    + by intros [-> ->].
  - split.
    + by intros [(e & -> & -> & ->) _].
    + intros [-> ->]. split; last done. by exists acquisition_error.
Qed.

Lemma get_opens x w : open_service x w.
Proof.
  split; first by apply acquire_exact. unfold get.
  destruct (Nat.eqb x source && permitted w) eqn:Hg.
  - apply andb_true_iff in Hg as [_ Hp].
    have Hempty : opened w = false.
    { unfold permitted in Hp. destruct (policy w); try done; by destruct (opened w). }
    split; first apply SameGraph. split; first done. split.
    + apply constant_live. change (proxy ∈ constants). by unfold constants; set_solver.
    + rewrite /table Hempty. split; first by rewrite lookup_empty.
      by rewrite insert_empty.
  - split; first apply SameGraph. split; last done.
    apply constant_live. by unfold constants; set_solver.
Qed.

Lemma active_descriptor w i :
  canonical i -> table w !! ticket_id i = Some (registration i) ->
  opened w = true /\ i = descriptor w.
Proof.
  intros Hfields. unfold table. destruct (opened w); last by rewrite lookup_empty.
  destruct (ticket_id i). rewrite lookup_singleton_eq. intros He. apply (inj Some) in He. split; first done.
  unfold canonical in Hfields. rewrite -He in Hfields. exact Hfields.
Qed.

Lemma release_exact w err last :
  release interface (descriptor w) err w last <-> last = finish w err.
Proof.
  change ((exists mid, mid = released w err ∧ last = emit mid Closed) <-> last = finish w err).
  split; first by intros (mid & -> & ->). intros ->. by exists (released w err).
Qed.

Lemma release_closes i w err : close_service i w err.
Proof.
  intros Hcanon Hrow. destruct (active_descriptor w i Hcanon Hrow) as [Hopen ->].
  split; first by apply release_exact. split; first apply finish_edit.
  rewrite final_table /table Hopen. apply map_eq. intros [].
  done.
Qed.

Lemma view_sampled w : sampled image (descriptor w) w (visible w).
Proof.
  split; first done. split; [apply same_extent|apply letters_bytes].
Qed.
