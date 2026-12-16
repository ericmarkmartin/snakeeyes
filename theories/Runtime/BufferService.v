From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit BufferExports BufferAccess.
Local Open Scope Z_scope.

Section Registration.
  Context {W B K : Type} `{Countable Id, Countable T}.
  Variable heap : W -> object_heap Id.
  Variable table : W -> gmap T (export_view Id B).
  Variable access : access_model W Id B K T Id.
  Local Notation view := (issued T Id B).
  Local Notation result := (api_result view Id).
  Variable canonical : view -> Prop.
  Variable get : Id -> W -> result * W.

  (* This service promises one fresh registration on success and
     preserves every outstanding registration on either exit. *)
  Definition opens x w :=
    let r := get x w in
    acquire access x 0 w r.1 r.2 /\ graph_edit (heap w) (heap r.2) /\
    match r.1 with
    | Returned i => canonical i /\ live (heap r.2) (provider i) /\
        table w !! ticket_id i = None /\
        table r.2 = <[ticket_id i := registration i]> (table w)
    | Raised e => live (heap r.2) e /\ table r.2 = table w
    end.

  Lemma keep_on_acquire x w t v :
    opens x w -> table w !! t = Some v -> table (get x w).2 !! t = Some v.
  Proof.
    unfold opens. destruct (get x w) as [[i|e] after]; cbn [fst snd].
    - intros (_ & _ & _ & _ & Hfresh & ->) Ht. rewrite lookup_insert_ne; congruence.
    - by intros (_ & _ & _ & ->).
  Qed.

  Variable finish : view -> W -> option Id -> W.

  (* The callback runs before dropping the provider. It may edit the
     object graph. At return, only this view's registration is gone. *)
  Definition closes i w err :=
    canonical i -> table w !! ticket_id i = Some (registration i) ->
    let after := finish i w err in
    release access i err w after /\ graph_edit (heap w) (heap after) /\
    table after = delete (ticket_id i) (table w).

  Lemma ended i w err :
    closes i w err -> canonical i -> table w !! ticket_id i = Some (registration i) ->
    table (finish i w err) !! ticket_id i = None.
  Proof.
    intros Hc Hi Hrow. by rewrite (proj2 (proj2 (Hc Hi Hrow))) lookup_delete_eq.
  Qed.

  Lemma keep_on_release i w err t :
    closes i w err -> canonical i -> table w !! ticket_id i = Some (registration i) ->
    ticket_id i ≠ t -> table (finish i w err) !! t = table w !! t.
  Proof.
    intros Hc Hi Hrow Hne. by rewrite (proj2 (proj2 (Hc Hi Hrow))) lookup_delete_ne.
  Qed.
End Registration.
