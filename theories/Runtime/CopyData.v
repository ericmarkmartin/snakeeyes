From Stdlib Require Import List Bool ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects OnError BufferLayout BufferOrder
  BufferAccess BufferCopy.
Import ListNotations.
Local Open Scope Z_scope.

Definition same_order (dst src : geometry) :=
  (contiguous c_order dst && contiguous c_order src) ||
  (contiguous f_order dst && contiguous f_order src).

Record region := Region {
  target_path : list motion;
  source_path : list motion;
  width : Z
}.

(* The noncontiguous loop increments the source index before it
   computes either address and wraps through zero on the last item. *)
Definition regions (dst src : geometry) :=
  if same_order dst src then [Region [] [] (byte_count src)] else
  map (fun ix => Region (moves dst ix) (moves src ix) (item_bytes src))
      (advance_first (coordinates (option_list (shape src)))).

Definition region_bytes (rs : list region) := fold_right (fun r n => width r + n) 0 rs.

Lemma region_coverage dst src :
  valid_geometry src -> (same_order dst src = false -> supplied (shape src)) ->
  region_bytes (regions dst src) = byte_count src.
Proof.
  intros [_ [_ H]] Hshape. unfold regions. destruct (same_order dst src).
  - unfold region_bytes. simpl. lia.
  - destruct (Hshape eq_refl) as [axes Ha]. rewrite Ha in H.
    destruct H as (_ & _ & Haxes & Hlen & _).
    assert (Hmap : forall indices,
      region_bytes (map (fun ix => Region (moves dst ix) (moves src ix) (item_bytes src))
                    indices) = Z.of_nat (length indices) * item_bytes src).
    { intros indices. unfold region_bytes. induction indices as [|ix xs IH]; first reflexivity.
      cbn [map fold_right width length]. rewrite IH Nat2Z.inj_succ. ring. }
    rewrite Hmap advanced_length Ha. cbn [option_list].
    rewrite (coordinates_length _ Haxes) Hlen. ring.
Qed.

(* A conservative domain for the indexed path. The implementation has
   no shape/rank check of its own. Length alone cannot justify its
   pointer arithmetic or even the number of entries read from indices. *)
Definition compatible limit dst src :=
  same_order dst src = true \/
  exists axes, shape src = Some axes /\ shape dst = Some axes /\
    item_bytes dst = item_bytes src /\
    safe_products limit 1 axes /\
    (forall ix, In ix (coordinates axes) ->
        valid_indices limit dst ix /\ valid_indices limit src ix).

Lemma compatible_coverage limit dst src :
  valid_geometry src -> compatible limit dst src ->
  region_bytes (regions dst src) = byte_count src.
Proof.
  intros Hs Hc. apply region_coverage; first done.
  intros Hslow. destruct Hc as [H|[axes [Ha _]]]; [congruence|by exists axes].
Qed.

Record copy_model (W O B K T E : Type) := CopyModel {
  access : access_model W O B K T E;
  fail_copy : copy_error -> W -> E -> W -> Prop;
  (* Allocation, alias, permission and provenance checks for the concrete
     storage. This includes disjointness of every memcpy source/target. *)
  permitted : issued T O B -> issued T O B -> list region -> W -> Prop;
  update_storage : issued T O B -> issued T O B -> list region -> W -> W -> Prop;
  read_bytes : W -> issued T O B -> list motion -> Z -> list Z -> Prop
}.
Arguments access {W O B K T E} _.
Arguments fail_copy {W O B K T E} _.
Arguments permitted {W O B K T E} _.
Arguments update_storage {W O B K T E} _.
Arguments read_bytes {W O B K T E} _.

Section ObjectCopy.
  Context {W O B K T E : Type}.
  Variable m : copy_model W O B K T E.
  Local Notation api := (access m).
  Local Notation drop := (release api).
  Implicit Types (d s : issued T O B).

  Definition view d := layout (contents d).
  Definition copied d s w after :=
    update_storage m d s (regions (view d) (view s)) w after /\
    forall r, In r (regions (view d) (view s)) ->
      exists data, Z.of_nat (length data) = width r /\
        read_bytes m w s (source_path r) (width r) data /\
        read_bytes m after d (target_path r) (width r) data.

  Definition move d s : effect W unit E :=
    if byte_count (view d) <? byte_count (view s)
    then reject (fail_copy m SmallerDestination)
    else fun w out after =>
       (out = Returned tt /\ copied d s w after) \/
       (same_order (view d) (view s) = false /\ reject (fail_copy m NoMemory) w out after).

  Definition both_supported w dst src :=
    match get_slot api w dst, get_slot api w src with
    | Some _, Some _ => true
    | _, _ => false
    end.

  Definition copy_data dst src : effect W unit E :=
    fun w =>
    if both_supported w dst src then
      chain (acquire api dst 285) (fun d =>
      chain (on_error drop d (acquire api src 284)) (fun s =>
      cleanup (release_all drop) [d;s] (move d s))) w
    else reject (fail_copy m Unsupported) w.

  (* A successful pair of requests may be separated by callbacks.
     Check storage in the world where the copy will actually run. *)
  Definition safe_copy limit dst src w :=
    both_supported w dst src = true ->
    forall d first s ready,
      acquire api dst 285 w (Returned d) first ->
      acquire api src 284 first (Returned s) ready ->
      byte_count (view s) <= byte_count (view d) ->
      compatible limit (view d) (view s) /\
      permitted m d s (regions (view d) (view s)) ready.

  Lemma copy_succeeded dst src w after :
    copy_data dst src w (Returned tt) after <->
    both_supported w dst src = true /\
    exists d first s ready written mid,
      acquire api dst 285 w (Returned d) first /\
      acquire api src 284 first (Returned s) ready /\
      byte_count (view s) <= byte_count (view d) /\
      copied d s ready written /\ drop d None written mid /\ drop s None mid after.
  Proof.
    unfold copy_data. destruct (both_supported w dst src).
    - rewrite chain_returned. split.
      + intros (d & first & Hd & Hnext). apply chain_returned in Hnext.
        destruct Hnext as (s & ready & Hs & written & Hmove & Hdrop).
        destruct Hdrop as (mid & Hdrops & final & Hfinal & ->).
        split; first done. exists d,first,s,ready,written,mid. split; first done. split; first done.
        unfold move in Hmove. destruct (_ <? _) eqn:Hlt.
        * destruct Hmove as [? [He _]]. discriminate.
        * apply Z.ltb_ge in Hlt. destruct Hmove as [[_ Hm]|[_ [? [He _]]]]; last discriminate.
          repeat (split; [assumption|]). assumption.
      + intros [_ (d & first & s & ready & written & mid & Hd & Hs & Hsize & Hm & H1 & H2)].
        exists d, first. split; first done. apply chain_returned. exists s, ready.
        split; first done. exists written. split.
        * unfold move. rewrite (proj2 (Z.ltb_ge _ _) Hsize). by left.
        * exists mid. split; first done. by exists after.
    - split; [intros [? [He _]]|intros [He _]]; discriminate.
  Qed.

  Lemma source_failure dst src w d first e mid after :
    both_supported w dst src = true ->
    acquire api dst 285 w (Returned d) first ->
    acquire api src 284 first (Raised e) mid ->
    drop d (Some e) mid after ->
    copy_data dst src w (Raised e) after.
  Proof.
    intros Hsupport Hd Hs Hdrop. unfold copy_data. rewrite Hsupport.
    apply chain_raised. right. exists d, first. split; first done.
    apply chain_raised. left. by exists mid.
  Qed.

  Lemma short_destination d s w out after :
    byte_count (view d) < byte_count (view s) ->
    move d s w out after <-> exists e, out = Raised e /\ fail_copy m SmallerDestination w e after.
  Proof. intros Hlt. unfold move. by rewrite (proj2 (Z.ltb_lt _ _) Hlt). Qed.
End ObjectCopy.
