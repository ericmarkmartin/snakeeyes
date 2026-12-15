From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.

(* The logical lifetime of one object-backed export. B identifies
   storage. Shape, strides, offsets, format and access to actual bytes
   belong to the corresponding exporter and binding. *)
Record export_view (Id B : Type) := ExportView {
  exporter : Id;
  storage_id : B;
  export_length : Z;
  export_writable : bool
}.
Arguments ExportView {Id B} _ _ _ _.
Arguments exporter {Id B} _.
Arguments storage_id {Id B} _.
Arguments export_length {Id B} _.
Arguments export_writable {Id B} _.

Definition allows_request {Id B} (write_required : bool) (view : export_view Id B) :=
  (0 <= export_length view)%Z /\ (write_required = true -> export_writable view = true).

Definition export_map (Ticket Id B : Type) `{Countable Ticket} :=
  gmap Ticket (export_view Id B).
Arguments export_map _ _ _ {_ _}.

Section Exports.
  Context `{Countable Ticket} {Id B : Type}.
  Implicit Types (m : gmap Ticket (export_view Id B)) (t u : Ticket) (view : export_view Id B).

  Definition has_export m (obj : Id) :=
    exists t view, m !! t = Some view /\ exporter view = obj.

  Lemma export_present m t view :
    m !! t = Some view -> has_export m (exporter view).
  Proof. intros Ht. by exists t, view. Qed.

  Lemma has_after_adding m t view obj :
    m !! t = None -> has_export (<[t := view]> m) obj <->
    exporter view = obj \/ has_export m obj.
  Proof.
    intros Hfresh.
    split.
    - intros (u & v & Hu & He). apply lookup_insert_Some in Hu as [[_ ->]|[_ Hu]].
      + by left.
      + right. by exists u, v.
    - intros [<-|(u & v & Hu & He)].
      + apply (export_present _ t). by rewrite lookup_insert_eq.
      + exists u, v. split; last done. have Hne : t ≠ u by congruence. by rewrite lookup_insert_ne.
  Qed.

  Lemma has_after_retiring m t obj :
    has_export (delete t m) obj <->
    exists u view, t ≠ u /\ m !! u = Some view /\ exporter view = obj.
  Proof.
    unfold has_export. split.
    - intros (u & view & Hu & He). apply lookup_delete_Some in Hu. exists u, view. tauto.
    - intros (u & view & Hne & Hu & He). exists u, view. by rewrite lookup_delete_ne.
  Qed.

  Lemma last_export m t obj :
    (forall u view, m !! u = Some view -> exporter view = obj -> t = u) ->
    ~has_export (delete t m) obj.
  Proof.
    intros Hlast Hactive. apply has_after_retiring in Hactive as (u & v & Hne & Hu & He).
    exact (Hne (Hlast _ _ Hu He)).
  Qed.

  Context {W E : Type}.
  Variable table : W -> gmap Ticket (export_view Id B).
  Variable unregister : Ticket -> export_view Id B -> W -> W -> Prop.
  Variable release : export_view Id B -> option E -> W -> W -> Prop.

  (* This profile records the point when a registration is removed.
     Subsequent release code can run arbitrary callbacks. In particular
     the final table need not be the table at removal. *)
  Definition retire_effect t view err w after :=
    table w !! t = Some view /\ exists mid, unregister t view w mid /\
      table mid = delete t (table w) /\ release view err mid after.

  Lemma retired_before_release t view err w after :
    retire_effect t view err w after ->
    exists mid, table mid !! t = None /\ release view err mid after.
  Proof.
    intros [_ (mid & _ & Hmid & Hafter)]. exists mid. by rewrite Hmid lookup_delete_eq.
  Qed.
End Exports.
