From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Indexed Length.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ArrayCapacity ArrayDrain ArrayProgram.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import LengthHint Collections SequenceIterator ArrayTrace ArrayWorker ArrayResize.
From SnakeEyes.Runtime Require Import HintProgram HintExample ArrayShape.
From SnakeEyes.Runtime Require Import EffectTrace HintTrace ArrayDrainExample.

(* A known iterable on which ordinary length succeeds. The estimate
   need not agree with the number of items that the iterator yields. *)
Local Notation len := (length_value maximum).

Definition close (x : obj) (err : option obj) w :=
  match x,err with
  | Target,Some e => World (input w) None (retained w) (Disposed Target e :: events w)
  | _,_ => w
  end.

Definition hint n : hint_protocol world obj obj maximum :=
  HintProtocol (λ _, succeed (Some n)) (λ _, succeed None) (λ _, succeed Item)
    (λ _ _, Declined) (λ _, false) (λ _ w after, after = w)
    (λ _ w e after, e = TypeFault /\ after = w)
    (λ _ w e after, e = Overflow /\ after = w)
    (λ x err w after, after = close x err w).

Definition defaults kind := match kind with ListPayload => eight | TuplePayload => ten end.
Definition get (_ : obj) := @succeed world _ obj Iterator.
Definition allocate := @succeed world _ obj Target.
Definition lists f dst := ArrayProgram.model (list_program f dst).
Definition tuples f := ArrayProgram.model (tuple_program f).
Definition protocol f n := ArrayWorker.protocol get dynamic (hint n) defaults
  allocate (lists f) (tuples f).

Definition payload (_ : array_kind) w dst xs := output w = Some (dst,xs).

Lemma contents f n :
  storage_laws (hint n) (lists f) (tuples f) payload (λ _, items) items.
Proof.
  apply (contents_laws (hint n) (list_service f) (tuple_service f) (read f) (read f)).
  - intros dst c w done it after [= <-] Hdrop.
    destruct it; simpl in Hdrop; subst; done.
  - intros c w dst done it after [= <- <-] Hdrop.
    destruct it; simpl in Hdrop; subst; done.
Qed.

Lemma estimate_at n kind src w :
  effect_at (estimate (hint n) (defaults kind) src) w (Returned n) w.
Proof. apply length_at. by intros. Qed.

Lemma tuple_run f n xs out last :
  packed f n xs = Some (out,last) ->
  effect_at (as_tuple (protocol f n) Source) (start xs) out last.
Proof.
  intros Hrun. apply (converted_tuple get dynamic (hint n) defaults allocate
    (lists f) (tuples f) Source (start xs) Iterator (start xs) n (start xs) out last last).
  - by intros.
  - apply estimate_at.
  - exact (execute_ok (tuple_program f) Iterator tt (S (length xs)) n (start xs) out last Hrun).
  - by intros.
Qed.

Lemma list_fill f n xs out last :
  listed f n xs = Some (out,last) ->
  effect_at (fill (protocol f n) Target Source) (start xs) out last.
Proof.
  intros Hrun. apply (converted_list get dynamic (hint n) defaults allocate
    (lists f) (tuples f) Source Target (start xs) Iterator (start xs) n (start xs) out last last).
  - by intros.
  - apply estimate_at.
  - exact (execute_ok (list_program f Target) Iterator tt (S (length xs)) n
      (start xs) out last Hrun).
  - by intros.
Qed.

Lemma tuple_aliases :
  effect_at (collect_iterator (protocol Available zero) TuplePayload Source)
    (start sample) (Returned Value) packed_result.
Proof. apply tuple_run. exact (proj1 aliases). Qed.

Lemma list_aliases :
  effect_at (collect_iterator (protocol Available zero) ListPayload Source)
    (start sample) (Returned Target) listed_result.
Proof.
  apply (SequenceIterator.list_success _ _ _ _ (start sample)); first by intros.
  apply list_fill. exact (proj1 (proj2 aliases)).
Qed.

Lemma tuple_failure :
  effect_at (collect_iterator (protocol (Retire Grow) one) TuplePayload Source)
    (start pair_input) (Raised Overflow) retired.
Proof. apply tuple_run. exact (proj1 (proj2 growing)). Qed.

Definition disposed := close Target (Some Overflow) deferred.

Lemma list_failure :
  effect_at (collect_iterator (protocol (Refuse Trim) eight) ListPayload Source)
    (start [Item]) (Raised Overflow) disposed.
Proof.
  apply (SequenceIterator.list_failure _ _ _ Target (start [Item]) _ deferred).
  - by intros.
  - apply list_fill. exact (proj2 shrinking).
  - by intros.
Qed.

Example final_account :
  kept retired = [Item] /\ kept deferred = [Item] /\ kept disposed = [].
Proof. repeat split; reflexivity. Qed.


(* The fixture exposes the last completed array through the ordinary
   collection view. A destination awaiting cleanup has no public shape. *)
Fixpoint latest (trace : list event) : option array_kind :=
  match trace with
  | [] => None
  | Start kind _ :: _ => Some kind
  | _ :: rest => latest rest
  end.

Definition observe (kind : array_kind) w dst : option (list obj) :=
  match output w,events w with
  | Some (x,xs),Finished _ _ :: _ =>
      match kind,latest (events w) with
      | ListPayload,Some ListPayload | TuplePayload,Some TuplePayload =>
          match decide (x = dst) with left _ => Some xs | right _ => None end
      | _,_ => None
      end
  | _,_ => None
  end.

Definition observer (base : collection_model world obj obj) : collection_model world obj obj := {|
  arrays := {|
    Indexed.contents := observe;
    index_failure := index_failure (arrays base);
    release_item := release_item (arrays base);
    commit_list := commit_list (arrays base)
  |};
  entries := entries base;
  exact_dict := exact_dict base;
  exact_array := λ kind w dst, match observe kind w dst with Some _ => true | None => false end;
  materialize := materialize base;
  new_dict := new_dict base;
  detach := detach base;
  drop_entries := drop_entries base;
  build_set := build_set base;
  set_elements := set_elements base
|}.

Definition custom (_ : world) (src : obj) :=
  match src with Source => true | _ => false end.

Definition profile base f n := SequenceIterator.model (protocol f n) (observer base) custom.

Example visible_arrays base :
  Indexed.contents (arrays (observer base)) TuplePayload packed_result Value = Some sample /\
  Indexed.contents (arrays (observer base)) ListPayload listed_result Target = Some sample /\
  Indexed.contents (arrays (observer base)) ListPayload deferred Target = None.
Proof. vm_compute. repeat split; reflexivity. Qed.
