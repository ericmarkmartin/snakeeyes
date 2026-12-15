From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  Length LengthHint Indexed Collections SequenceIterator ArrayDrain ArrayTrace
  ArrayWorker ArrayProgram ArrayResize ArrayEvaluation HintExample ArrayDrainExample
  ArrayClient ArrayEnd.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import ArrayExecution.

From SnakeEyes.Runtime Require Import ArrayCapacity ArraySchedule.

(* On a list failure the collection caller still releases its target.
   The tuple worker has already accounted for the entire private cursor. *)
Definition cleanup_failed kind e w :=
  match kind with
  | ListPayload => close Target (Some e) w
  | TuplePayload => w
  end.

Definition old_output kind w :=
  match kind with
  | ListPayload => None
  | TuplePayload => output w
  end.

Definition saved_prefix f (xs : list obj) :=
  match f with Retire _ => xs | _ => [] end.

Definition dropped (item : option obj) (e : obj) :=
  match item with None => [] | Some x => [(x,e)] end.

Record cleanup_facts kind f (c : cursor obj) before item e after : Prop := CleanupFacts {
  remaining : input after = input before;
  previous : output after = old_output kind before;
  saved_slots : retained after = saved_prefix f (items c) ++ retained before;
  released : drops (events after) = dropped item e ++ drops (events before)
}.

Section Abort.
  Context {A : Type}.
  Variable kind : array_kind.
  Variable f : failure.
  Variable dst : obj.
  Variable deliver_to : cursor obj -> obj.
  Variable reply : cursor obj -> A.
  Variable it : obj.
  Variable token : unit.
  Local Notation service := (allocator kind f dst deliver_to reply).
  Local Notation p := (worker (maximum:=maximum) kind service (read f)).
  Local Notation m := (ArrayProgram.model p).

  Lemma resize_abort stage c item w e after :
    prepare kind service stage c item w = (Raised e,after) ->
    blocks f stage = true /\ e = Overflow /\
    (exists amount, request kind stage c = Some amount) /\
    cleanup_facts kind f c w item e (cleanup_failed kind e after).
  Proof.
    rewrite /prepare. destruct (request kind stage c) as [amount|]; last discriminate.
    change (ArrayResize.resize service stage c amount w) with (resize kind f stage c amount w).
    rewrite /resize /blocks.
    destruct f as [| |s|s]; try discriminate.
    all: destruct (same_stage stage s); try discriminate.
    all: intros [= <- <-]; split; first done.
    all: split; first done.
    all: split; first by exists amount.
    all: destruct kind,item; constructor; reflexivity.
  Qed.

  Lemma read_abort c w e mid after :
    ArrayDrain.read m it token w (Raised e) mid ->
    ArrayDrain.cancel m c e mid after ->
    f = EndError /\ e = Other /\ input w = [] /\
    cleanup_facts kind f c w None e (cleanup_failed kind e after).
  Proof.
    intros Hr ->. apply (read_result p) in Hr.
    change (read f it token w = (Raised e,mid)) in Hr.
    rewrite /read in Hr. destruct (input w) as [|x xs]; last discriminate.
    destruct f; try discriminate. injection Hr as <- <-.
    split; first done. split; first done. split; first done.
    destruct kind; constructor; reflexivity.
  Qed.

  Lemma growth_abort c w x mid e after :
    ArrayDrain.read m it token w (Returned (Some x)) mid ->
    store m c x mid (Raised e) after ->
    blocks f Grow = true /\ e = Overflow /\
    (exists amount, before_store kind (capacity c) (used c) = Some amount) /\
    input w = x :: input mid /\ output mid = output w /\
    retained mid = retained w /\ drops (events mid) = drops (events w) /\
    cleanup_facts kind f c mid (Some x) e (cleanup_failed kind e after).
  Proof.
    intros Hr Hstore. apply (stored_result p) in Hstore.
    change (append kind service c x mid = (Raised e,after)) in Hstore.
    rewrite /append /bind in Hstore.
    destruct (prepare kind service Grow c (Some x) mid) as [[d|err] last] eqn:Hp;
      first discriminate.
    injection Hstore as <- <-.
    have [Hb [He [Hreq Hfacts]]] := resize_abort _ _ _ _ _ _ Hp.
    split; first done. split; first done. split; first done.
    apply (read_result p) in Hr. change (read f it token w = (Returned (Some x),mid)) in Hr.
    rewrite /read in Hr. destruct (input w) as [|y ys]; first by destruct f; discriminate.
    by injection Hr as <- <-.
  Qed.

  Lemma trim_abort c w mid e after :
    ArrayDrain.read m it token w (Returned None) mid ->
    ArrayDrain.finish m c mid (Raised e) after ->
    blocks f Trim = true /\ e = Overflow /\
    (exists amount, before_finish kind (capacity c) (used c) = Some amount) /\
    input w = [] /\
    cleanup_facts kind f c w None e (cleanup_failed kind e after).
  Proof.
    intros Hr Hfinish. apply (finished_result p) in Hfinish.
    change (ArrayResize.finish kind service c mid = (Raised e,after)) in Hfinish.
    rewrite /ArrayResize.finish /bind in Hfinish.
    destruct (prepare kind service Trim c None mid) as [[d|err] last] eqn:Hp;
      first discriminate.
    injection Hfinish as <- <-.
    have [Hb [He [Hreq Hfacts]]] := resize_abort _ _ _ _ _ _ Hp.
    split; first done. split; first done. split; first done.
    apply (read_result p) in Hr. change (read f it token w = (Returned None,mid)) in Hr.
    rewrite /read in Hr. destruct (input w); last discriminate.
    split; first done. destruct f; try discriminate;
      injection Hr as <-; destruct Hfacts; constructor; done.
  Qed.
End Abort.
