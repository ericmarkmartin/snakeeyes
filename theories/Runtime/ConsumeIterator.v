From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop Protocol Iteration
  IteratorDispatch.

(* Process a stream of owned references with a borrowed destination.
   PyIter_Next normalizes StopIteration before handing control back to
   this consumer. Ordinary failures retain their pending exception. *)
Record consume_protocol (W O E : Type) := ConsumeProtocol {
  open_stream : O -> effect W O E;
  next_item : O -> effect W (option O) E;
  accept_item : O -> O -> effect W unit E;
  release_item : O -> option E -> W -> W -> Prop
}.
Arguments ConsumeProtocol {W O E} _ _ _ _.
Arguments open_stream {W O E} _.
Arguments next_item {W O E} _.
Arguments accept_item {W O E} _.
Arguments release_item {W O E} _.

Definition consume_iterator {W O S E} (protocol : iteration_protocol W O S E)
    (advance : O -> effect W (option O) E) (stop : E -> bool) dismiss put :=
  ConsumeProtocol (get_iterator protocol Synchronous) (iterator_next advance stop dismiss)
    put (release_iterator protocol).

Section Consume.
  Context {W O E : Type}.
  Variable m : consume_protocol W O E.
  Local Notation get := (open_stream m).
  Local Notation advance := (next_item m).
  Local Notation put := (accept_item m).
  Local Notation drop := (release_item m).
  Implicit Types (x it src key : O) (w mid after : W) (e : E).

  (* The order on a failed insertion is iterator first, item second.
     On success only the item is released before the next iteration. *)
  Inductive consume_step x it (cursor : unit) w : api_result (unit + unit) E -> W -> Prop :=
  | Continue key mid accepted after :
      advance it w (Returned (Some key)) mid ->
      put x key mid (Returned tt) accepted ->
      drop key None accepted after ->
      consume_step x it cursor w (Returned (inl tt)) after
  | Done mid after :
      advance it w (Returned None) mid -> drop it None mid after ->
      consume_step x it cursor w (Returned (inr tt)) after
  | ReadError e mid after :
      advance it w (Raised e) mid -> drop it (Some e) mid after ->
      consume_step x it cursor w (Raised e) after
  | StoreError key mid e failed closed after :
      advance it w (Returned (Some key)) mid -> put x key mid (Raised e) failed ->
      drop it (Some e) failed closed -> drop key (Some e) closed after ->
      consume_step x it cursor w (Raised e) after.

  Definition drain x it := iterate (consume_step x it) tt.
  Definition consume x src := chain (get src) (drain x).

  (* Only worlds reachable from an admitted call need a valid iterator
     and a writable destination. Check the destination after next,
     since this callback may have reentered the runtime. *)
  Variable admitted : W -> O -> O -> Prop.
  Definition initial x it w :=
    exists src before, admitted before x src /\ get src before (Returned it) w.
  Definition active x it w :=
    reached (consume_step x it) (λ _, tt) (initial x it) tt w.

  Lemma opened x src it w mid :
    admitted w x src -> get src w (Returned it) mid -> active x it mid.
  Proof. intros Hvalid Hget. apply (Beginning (consume_step x it) (λ _, tt) (initial x it)). by exists src,w. Qed.

  Lemma resumed x it w after :
    active x it w ->
    consume_step x it tt w (Returned (inl tt)) after -> active x it after.
  Proof. intros Hbefore Hstep. eapply Continuing; eassumption. Qed.

  Record safety (has : W -> O -> capability -> bool) (allowed : W -> O -> O -> Prop) : Prop := {
    can_read : forall x it w, active x it w -> supports CheckIterator (has w it) = true;
    can_store : forall x it w key mid, active x it w ->
      advance it w (Returned (Some key)) mid -> allowed mid x key
  }.
End Consume.
