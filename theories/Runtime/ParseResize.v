From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list gmap.
From SnakeEyes.Runtime Require Import Result Effects Indexed SequenceStorage StringMutation
  BufferExports BufferAccess ByteArrayExports ExportResize ParseScalars ParseStrings ParseViews
  ParsePinned.
Local Open Scope Z_scope.

(* A truth callback makes an in-place write through an alias and then
   attempts to grow the same array. It may catch the resulting exception.
   The initial data, position, value and catch policy are caller evidence. *)
Record edit := Edit {
  before : StringMutation.cells;
  position : Z;
  value : Z;
  resume : option bool
}.
Definition changed op := replace_at (before op) (position op) (Some (value op)).
Definition new_size op := Z.of_nat (length (before op)) + 1.

Section Test.
  Context {W O B K T E : Type} `{Countable T, Countable O}.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable mutation : mutation_model W O E.
  Variable project : W -> byte_state T O B.
  Variable clear : E -> W -> W -> Prop.
  Local Notation access := (exports (sources vm)).
  Variable i : issued T O B.
  Variable op : edit.
  Local Notation id := (provider i).
  Local Notation key := (storage_id (registration i)).

  Definition respond (e : E) : effect W bool E :=
    match resume op with
    | None => λ w out after, out = Raised e /\ after = w
    | Some b => λ w out after, out = Returned b /\ clear e w after
    end.

  Definition modify w mid :=
    project mid = store_bytes (project w) id key (changed op) /\
    storage_view mutation MutableBytes mid id (changed op).

  (* This description of the callback permits a successful resize.
     The active ticket is what excludes that branch. *)
  Definition attempt : effect W bool E :=
    λ w out after, exists mid obj data status ready, modify w mid /\
      resize mutation MutableBytes id (changed op) (new_size op) mid obj data status ready /\
      match status with
      | Returned _ => out = Returned true /\ after = ready
      | Raised e => respond e ready out after
      end.

  Record known x y w acquired : Prop := {
    acquisition : forall r next, acquire access x 0 w r next -> r = Returned i /\ next = acquired;
    valid : valid_byte_state (project acquired);
    registered : active_exports (project acquired) !! ticket_id i = Some (registration i);
    payload : byte_arrays (project acquired) !! id = Some (key,before op);
    index : exists old, at_index (before op) (position op) = Some old;
    byte : 0 <= value op < 256;
    test : forall r next, truth sm y acquired r next -> attempt acquired r next
  }.

  Definition observation acquired out after :=
    at_index (changed op) (position op) = Some (Some (value op)) /\
    exists mid err failed ready, modify acquired mid /\
      active_exports (project mid) !! ticket_id i = Some (registration i) /\
      StringMutation.fail mutation ActiveExport mid err failed /\
      storage_view mutation MutableBytes failed id (changed op) /\
      respond err failed out ready /\
      BufferAccess.release access i (pending out) ready after.

  Theorem blocked (laws : reflects_arrays mutation project) x y w acquired out after :
    known x y w acquired -> pinned vm sm x y w out after ->
    acquire access x 0 w (Returned i) acquired /\ observation acquired out after.
  Proof.
    intros [Hget Hv Ht Hp [old Hi] Hb Htest] (r & first & Hg & Hr).
    destruct (Hget _ _ Hg) as [-> ->]. split; first done.
    destruct Hr as (ready & Hcall & Hd).
    destruct (Htest _ _ Hcall) as
      (mid & obj & data & status & failed & [He Hs] & Hresize & Hend).
    have Hlength : length (changed op) = length (before op) by eapply replace_at_length; eassumption.
    have Hvalid : valid_byte_state (project mid).
    { rewrite He. apply store_valid; first done.
      - apply byte_cells_write; last done. by eapply (proj1 Hv).
      - right. by exists (before op). }
    have Hticket : active_exports (project mid) !! ticket_id i = Some (registration i).
    { by rewrite He. }
    destruct (guarded_from_ticket mutation project laws mid (ticket_id i) (registration i)
      (changed op) (new_size op) obj data status failed Hvalid Hticket Hs
      ltac:(rewrite /new_size; lia) Hresize) as [-> [-> [[_ [_ Hstorage]] Hcheck]]].
    have Hgrow : (new_size op =? Z.of_nat (length (changed op))) = false.
    { rewrite Hlength. apply Z.eqb_neq. rewrite /new_size. lia. }
    rewrite Hgrow in Hcheck. destruct Hcheck as (e & -> & Hfail).
    split; first by eapply replacement_visible; eassumption.
    by exists mid,e,failed,ready.
  Qed.

  Lemma propagated acquired out after :
    resume op = None -> observation acquired out after ->
    exists mid e failed, modify acquired mid /\
      StringMutation.fail mutation ActiveExport mid e failed /\
      out = Raised e /\ BufferAccess.release access i (Some e) failed after.
  Proof.
    intros Hpolicy [_ (mid & e & failed & ready & Hm & _ & Hfail & _ & Hr & Hd)].
    rewrite /respond Hpolicy in Hr. destruct Hr as [-> ->]. by exists mid,e,failed.
  Qed.

  Lemma caught b acquired out after :
    resume op = Some b -> observation acquired out after ->
    out = Returned b /\ exists mid e failed ready, modify acquired mid /\
      StringMutation.fail mutation ActiveExport mid e failed /\ clear e failed ready /\
      BufferAccess.release access i None ready after.
  Proof.
    intros Hpolicy [_ (mid & e & failed & ready & Hm & _ & Hfail & _ & Hr & Hd)].
    rewrite /respond Hpolicy in Hr. destruct Hr as [-> Hclear]. split; first done.
    by exists mid,e,failed,ready.
  Qed.
End Test.
