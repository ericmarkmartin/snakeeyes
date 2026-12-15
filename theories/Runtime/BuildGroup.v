From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain.

(* A successful allocation gives the worker a private, incomplete
   sequence. Every store consumes one new reference. Cancellation receives
   the state after the unused arguments have been processed. *)
Record sequence (W O E R : Type) := Sequence {
  allocate : nat -> effect W R E;
  store : R -> O -> W -> R -> W -> Prop;
  deliver : R -> W -> O -> W -> Prop;
  cancel : R -> E -> W -> W -> Prop
}.
Arguments Sequence {W O E R} _ _ _ _.
Arguments allocate {W O E R} _.
Arguments store {W O E R} _.
Arguments deliver {W O E R} _.
Arguments cancel {W O E R} _.

Section Group.
  Context {W O E R : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable ops : sequence W O E R.
  Local Notation task := (effect W O E).

  Fixpoint fill (jobs : list task) (r : R) : task :=
    λ w out after,
      match jobs with
      | [] => exists x, out = Returned x /\ deliver ops r w x after
      | make :: more =>
          exists got mid, make w got mid /\
          match got with
          | Returned x => exists next written, store ops r x mid next written /\
                              fill more next written out after
          | Raised original => exists e cleaned, out = Raised e /\
                discard m replace more original mid e cleaned /\ cancel ops r e cleaned after
          end
      end.

  Definition group (jobs : list task) : task := λ w out after,
    exists start mid, allocate ops (length jobs) w start mid /\
      match start with
      | Returned r => fill jobs r mid out after
      | Raised original => exists e, out = Raised e /\ discard m replace jobs original mid e after
      end.

  Definition automatic (jobs : list task) : task :=
    match jobs with
    | [] => succeed (none_value m)
    | [make] => make
    | _ => group jobs
    end.

  (* 'stored' records a successful prefix, including the world left by
     each conversion and the exact list of objects passed to storage. *)
  Fixpoint stored (jobs : list task) (r : R) (w : W) (xs : list O) (last : R) (after : W) :=
    match jobs with
    | [] => xs = [] /\ last = r /\ after = w
    | make :: more => exists x mid next written tail,
        xs = x :: tail /\ make w (Returned x) mid /\
        store ops r x mid next written /\ stored more next written tail last after
    end.

  Lemma stored_count jobs r w xs last after :
    stored jobs r w xs last after -> length xs = length jobs.
  Proof.
    revert r w xs. induction jobs as [|make jobs IH]; intros r w xs.
    - by intros [-> _].
    - intros (x & mid & next & written & tail & -> & _ & _ & H).
      exact (f_equal S (IH _ _ _ H)).
  Qed.

  Lemma fill_returned jobs r w x after :
    fill jobs r w (Returned x) after <->
    exists xs last ready, stored jobs r w xs last ready /\ deliver ops last ready x after.
  Proof.
    revert r w. induction jobs as [|make more IH]; intros r w; split.
    - intros (y & [= <-] & H). by exists [],r,w.
    - intros (xs & last & ready & (_ & -> & ->) & H). by exists x.
    - intros ([y|e] & mid & Hmake & H).
      + destruct H as (next & written & Hstore & Hfill).
        apply IH in Hfill as (tail & last & ready & Hs & Hd).
        exists (y :: tail),last,ready. split; last done.
        by exists y,mid,next,written,tail.
      + by destruct H as (failed & cleaned & Hout & _).
    - intros (xs & last & ready & (y & mid & next & written & tail & -> & Hmake & Hstore & Hs) & Hd).
      exists (Returned y),mid. split; first done. exists next,written. split; first done.
      apply IH. by exists tail,last,ready.
  Qed.

  Theorem success jobs w x after :
    group jobs w (Returned x) after <->
    exists r start xs last ready,
      allocate ops (length jobs) w (Returned r) start /\
      stored jobs r start xs last ready /\ deliver ops last ready x after.
  Proof.
    split.
    - intros ([r|e] & start & Ha & H).
      + apply fill_returned in H as (xs & last & ready & Hs & Hd). by exists r,start,xs,last,ready.
      + by destruct H as (failed & Hout & _).
    - intros (r & start & xs & last & ready & Ha & Hs & Hd).
      exists (Returned r),start. split; first done. apply fill_returned. by exists xs,last,ready.
  Qed.

  Definition interrupted (jobs : list task) (r : R) (w : W) (e : E) (after : W) :=
    exists before make more xs last ready original mid cleaned,
      jobs = before ++ make :: more /\ stored before r w xs last ready /\
      make ready (Raised original) mid /\
      discard m replace more original mid e cleaned /\ cancel ops last e cleaned after.

  Lemma fill_raised jobs r w e after :
    fill jobs r w (Raised e) after <-> interrupted jobs r w e after.
  Proof.
    revert r w. induction jobs as [|make more IH]; intros r w; split.
    - by intros (x & Hout & _).
    - intros ([|j before] & f & tail & xs & last & ready & err & mid & cleaned & H & _); done.
    - intros ([y|err] & mid & Hmake & H).
      + destruct H as (next & written & Hstore & Hfill).
        apply IH in Hfill as (before & f & tail & xs & last & ready & err & endjob &
          cleaned & Heq & Hs & Hf & Hd & Hc).
        exists (make :: before),f,tail,(y :: xs),last,ready,err,endjob,cleaned.
        split; first by rewrite Heq. split; last done.
        by exists y,mid,next,written,xs.
      + destruct H as (failure & cleaned & [= <-] & Hd & Hc).
        by exists [],make,more,[],r,w,err,mid,cleaned.
    - intros ([|j before] & f & tail & xs & last & ready & err & mid & cleaned &
        Heq & Hs & Hf & Hd & Hc).
      + simpl in Heq. injection Heq as <- <-. destruct Hs as (_ & -> & ->).
        exists (Raised err),mid. split; first done. by exists e,cleaned.
      + simpl in Heq. injection Heq as <- Heq.
        destruct Hs as (y & during & next & written & suffix & -> & Hmake & Hstore & Hs).
        exists (Returned y),during. split; first done. exists next,written. split; first done.
        apply IH. by exists before,f,tail,suffix,last,ready,err,mid,cleaned.
  Qed.

  Theorem failure jobs w e after :
    group jobs w (Raised e) after <->
    (exists original mid, allocate ops (length jobs) w (Raised original) mid /\
      discard m replace jobs original mid e after) \/
    (exists r start, allocate ops (length jobs) w (Returned r) start /\
      interrupted jobs r start e after).
  Proof.
    split.
    - intros ([r|err] & start & Ha & H).
      + right. exists r,start. split; first done. by apply fill_raised.
      + destruct H as (fault & [= <-] & Hd). left. by exists err,start.
    - intros [(err & start & Ha & Hd)|(r & start & Ha & H)].
      + exists (Raised err),start. split; first done. by exists e.
      + exists (Returned r),start. split; first done. by apply fill_raised.
  Qed.
End Group.
