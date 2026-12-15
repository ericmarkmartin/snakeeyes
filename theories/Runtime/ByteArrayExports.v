From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage StringMutation BufferExports.

(* Full, contiguous bytearray exports. The stable part of a view is its
   buffer identity and extent. Even a read-only view may observe a later
   write through another alias. None denotes an uninitialized byte. *)
Definition byte_cells (data : cells) :=
  forall c, Some c ∈ data -> (0 <= c < 256)%Z.

Lemma byte_cells_write data n c :
  byte_cells data -> (0 <= c < 256)%Z ->
  byte_cells (replace_at data n (Some c)).
Proof.
  intros Hold Hc x Hx. apply replace_at_member in Hx as [[= ->]|Hx]; auto.
Qed.

Lemma byte_cells_resize data n :
  byte_cells data -> byte_cells (resized data n).
Proof.
  intros Hold c Hc. rewrite /resized elem_of_app in Hc. destruct Hc as [Hc|Hc].
  - apply Hold. rewrite -(firstn_skipn (Z.to_nat n) data) elem_of_app. by left.
  - apply list_elem_of_In, repeat_spec in Hc. discriminate.
Qed.

Record byte_state (Ticket Id B : Type) `{Countable Ticket, Countable Id} := ByteState {
  byte_arrays : gmap Id (B * cells);
  active_exports : gmap Ticket (export_view Id B)
}.
Arguments byte_state _ _ _ {_ _ _ _}.
Arguments ByteState {Ticket Id B _ _ _ _} _ _.
Arguments byte_arrays {Ticket Id B _ _ _ _} _.
Arguments active_exports {Ticket Id B _ _ _ _} _.

Section Storage.
  Context {B : Type} `{Countable Ticket, Countable Id}.
  Implicit Types (s : byte_state Ticket Id B) (t : Ticket) (x : Id)
    (view other : export_view Id B) (key : B) (data : cells).

  Definition full_view x key data writable :=
    ExportView x key (Z.of_nat (length data)) writable.

  Definition fits_array s view :=
    exists data, byte_arrays s !! exporter view = Some (storage_id view, data) /\
      export_length view = Z.of_nat (length data).

  Definition valid_byte_state s :=
    (forall x key data, byte_arrays s !! x = Some (key, data) -> byte_cells data) /\
    (forall t view, active_exports s !! t = Some view -> fits_array s view).

  Definition add_export s t view :=
    ByteState (byte_arrays s) (<[t := view]> (active_exports s)).
  Definition remove_export s t :=
    ByteState (byte_arrays s) (delete t (active_exports s)).
  Definition store_bytes s x key data :=
    ByteState (<[x := (key, data)]> (byte_arrays s)) (active_exports s).

  Lemma add_export_valid s t view :
    valid_byte_state s -> fits_array s view -> valid_byte_state (add_export s t view).
  Proof.
    intros [Hbytes Hviews] Hfits. split; first done. intros u v Hrow. simpl in Hrow.
    apply lookup_insert_Some in Hrow as [[_ <-]|[_ Hrow]]; first done.
    exact (Hviews _ _ Hrow).
  Qed.

  Lemma remove_export_valid s t :
    valid_byte_state s -> valid_byte_state (remove_export s t).
  Proof.
    intros [Hbytes Hviews]. split; first done. intros u v Hrow. simpl in Hrow.
    apply lookup_delete_Some in Hrow as [_ Hrow]. exact (Hviews _ _ Hrow).
  Qed.

  Lemma same_owner_layout s t u view other :
    valid_byte_state s -> active_exports s !! t = Some view ->
    active_exports s !! u = Some other -> exporter view = exporter other ->
    storage_id view = storage_id other /\ export_length view = export_length other.
  Proof.
    intros [_ Hviews] Ht Hu Hsame.
    destruct (Hviews _ _ Ht) as (a & Ha & ->), (Hviews _ _ Hu) as (b & Hb & ->).
    rewrite Hsame in Ha. split; congruence.
  Qed.

  (* A same-size write at the same storage identity remains possible
     with any number of live exports. A move needs a separate proof that
     all exports of this array have ended. *)
  Lemma store_valid s x key data :
    valid_byte_state s -> byte_cells data ->
    (~has_export (active_exports s) x \/
      exists old, byte_arrays s !! x = Some (key, old) /\ length data = length old) ->
    valid_byte_state (store_bytes s x key data).
  Proof.
    intros [Hbytes Hviews] Hdata Hchange. split.
    - intros y k contents Hrow. simpl in Hrow.
      apply lookup_insert_Some in Hrow as [[_ [= <- <-]]|[_ Hrow]]; first done.
      by apply (Hbytes y k).
    - intros t view Hrow. destruct (Hviews _ _ Hrow) as (old & Hold & Hsize).
      rewrite /fits_array /=. destruct (decide (x = exporter view)) as [Heq|Hne].
      + subst x. destruct Hchange as [Hnone|(before & Hbefore & Hlen)].
        * exfalso. apply Hnone. by exists t, view.
        * rewrite Hold in Hbefore. injection Hbefore as <- <-.
          exists data. by rewrite lookup_insert_eq Hlen.
      + exists old. by rewrite lookup_insert_ne.
  Qed.

  Lemma layout_pinned s t view key data :
    valid_byte_state s -> active_exports s !! t = Some view ->
    byte_arrays s !! exporter view = Some (key, data) ->
    key = storage_id view /\ Z.of_nat (length data) = export_length view.
  Proof.
    intros [_ Hviews] Ht Hd. destruct (Hviews _ _ Ht) as (old & Hold & ->). split; congruence.
  Qed.

  Context {W E : Type}.
  Variable model : mutation_model W Id E.
  Variable project : W -> byte_state Ticket Id B.

  (* Additional, hidden exports are allowed. A binding only needs the
     implication from a known outstanding ticket to its export check. *)
  Record reflects_arrays : Prop := {
    data_agrees : forall w x key data, byte_arrays (project w) !! x = Some (key, data) ->
      contents model MutableBytes w x = Some data;
    export_checked : forall w x, has_export (active_exports (project w)) x ->
      exported model w x = true
  }.

  Lemma export_extent (laws : reflects_arrays) w t view old :
    valid_byte_state (project w) -> active_exports (project w) !! t = Some view ->
    storage_view model MutableBytes w (exporter view) old ->
    export_length view = Z.of_nat (length old).
  Proof.
    intros [_ Hviews] Ht [Hdata _]. destruct (Hviews _ _ Ht) as (data & Hd & ->).
    have Hagree := data_agrees laws _ _ _ _ Hd. congruence.
  Qed.

  Lemma resize_during_export (laws : reflects_arrays) w t view old n y data out after :
    valid_byte_state (project w) -> active_exports (project w) !! t = Some view ->
    storage_view model MutableBytes w (exporter view) old -> (0 <= n)%Z ->
    resize model MutableBytes (exporter view) old n w y data out after ->
    y = exporter view /\ data = old /\
      if Z.eqb n (export_length view)
      then out = Returned tt /\ after = w
      else retained model ActiveExport w out after.
  Proof.
    intros Hvalid Ht Hstorage Hn Hresize.
    rewrite (export_extent laws _ _ _ _ Hvalid Ht Hstorage).
    destruct (Z.eqb n (Z.of_nat (length old))) eqn:Heq.
    - apply Z.eqb_eq in Heq. subst n. by apply unchanged_size in Hresize.
    - apply Z.eqb_neq in Heq. eapply exported_resize; [done|done| |exact Hresize].
      apply (export_checked laws). eapply export_present; eassumption.
  Qed.
End Storage.
