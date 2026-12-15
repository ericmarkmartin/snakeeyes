From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain BuildGroup.

Section Payload.
  Context {W O E R : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable ops : sequence W O E R.
  Variable prefix : R -> list O.
  Variable view : W -> O -> list O -> Prop.
  Local Notation task := (effect W O E).

  Record storage_laws : Prop := StorageLaws {
    starts_empty n w r start :
      allocate ops n w (Returned r) start -> prefix r = [];
    records_item r x w r' after :
      store ops r x w r' after -> prefix r' = prefix r ++ [x];
    publishes_items r w o after :
      deliver ops r w o after -> view after o (prefix r)
  }.

  Lemma stored_prefix jobs r w xs last after :
    storage_laws -> stored ops jobs r w xs last after ->
    prefix last = prefix r ++ xs.
  Proof.
    intros H. revert r w xs. induction jobs as [|make jobs IH]; intros r w xs.
    - intros (-> & -> & ->). by rewrite app_nil_r.
    - intros (x & mid & next & written & tail & -> & _ & Hs & Hr).
      by rewrite (IH _ _ _ Hr) (records_item H _ _ _ _ _ Hs) -app_assoc.
  Qed.

  Definition produces (make : task) (x : O) :=
    forall w y after, make w (Returned y) after -> y = x.

  Lemma stored_known jobs r w xs last after expected :
    Forall2 produces jobs expected ->
    stored ops jobs r w xs last after -> xs = expected.
  Proof.
    intros H. revert r w xs. induction H as [|make x jobs ys Hmake Hmore IH]; intros r w xs.
    - by intros [-> _].
    - intros (y & mid & next & written & tail & -> & Hy & _ & H).
      by rewrite (Hmake _ _ _ Hy) (IH _ _ _ H).
  Qed.

  Theorem payload jobs w result after :
    storage_laws -> group m replace ops jobs w (Returned result) after ->
    exists r start xs last ready,
      allocate ops (length jobs) w (Returned r) start /\
      stored ops jobs r start xs last ready /\
      length xs = length jobs /\ view after result xs.
  Proof.
    intros H Hrun. apply success in Hrun as (r & start & xs & last & ready & Ha & Hs & Hd).
    exists r,start,xs,last,ready. split; first done. split; first done. split.
    - exact (stored_count _ _ _ _ _ _ _ Hs).
    - have Hv := publishes_items H _ _ _ _ Hd.
      by rewrite (stored_prefix _ _ _ _ _ _ H Hs) (starts_empty H _ _ _ _ Ha) /= in Hv.
  Qed.

  Theorem known jobs expected w result after :
    storage_laws -> Forall2 produces jobs expected ->
    group m replace ops jobs w (Returned result) after -> view after result expected.
  Proof.
    intros H Hknown Hrun.
    destruct (payload _ _ _ _ H Hrun) as (r & start & xs & last & ready & _ & Hs & _ & Hv).
    by rewrite -(stored_known _ _ _ _ _ _ _ Hknown Hs).
  Qed.

  Lemma known_objects xs :
    Forall2 produces (transfers xs) xs.
  Proof.
    induction xs as [|x xs IH]; first done. constructor; last done.
    by intros w y after [[= ->] _].
  Qed.

  (* An immediately destroyed private sequence releases only its
     initialized prefix. Other release policies use cancel directly. *)
  Definition immediate_drop :=
    forall r e w after, cancel ops r e w after ->
      dispose m (rev (prefix r)) e w after.

  Theorem unwind jobs w e after :
    storage_laws -> immediate_drop -> group m replace ops jobs w (Raised e) after ->
    (exists original mid, allocate ops (length jobs) w (Raised original) mid /\
      discard m replace jobs original mid e after) \/
    (exists r start before make more xs last ready original mid cleaned,
      jobs = before ++ make :: more /\
      allocate ops (length jobs) w (Returned r) start /\
      stored ops before r start xs last ready /\
      make ready (Raised original) mid /\
      discard m replace more original mid e cleaned /\ dispose m (rev xs) e cleaned after).
  Proof.
    intros H Hdrop Hrun. apply failure in Hrun as [Ha|Hrun]; first by left.
    destruct Hrun as (r & start & Ha & before & make & more & xs & last & ready &
      original & mid & cleaned & Hjobs & Hs & Hmake & Hd & Hc).
    right. exists r,start,before,make,more,xs,last,ready,original,mid,cleaned.
    have Hrelease := Hdrop _ _ _ _ Hc.
    rewrite (stored_prefix _ _ _ _ _ _ H Hs) (starts_empty H _ _ _ _ Ha) /= in Hrelease.
    done.
  Qed.
End Payload.
