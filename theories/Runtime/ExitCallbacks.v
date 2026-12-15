From Stdlib Require Import Lia ZArith ssreflect.
From stdpp Require Import list.

(* Process-wide low-level cleanup. These callbacks run after Python
   interpreter teardown, separately from interpreter exit handlers. *)
Definition exit_capacity := 32%nat.
Record exit_model (W F : Type) := ExitModel {
  exit_stack : W -> list F;
  registration_open : W -> Prop;
  install_exit : F -> W -> bool -> W -> Prop;
  remove_exit : F -> W -> W -> Prop;
  call_exit : F -> W -> W -> Prop;
  flush_exit : W -> W -> Prop
}.
Arguments ExitModel {W F} _ _ _ _ _ _.
Arguments exit_stack {W F} _.
Arguments registration_open {W F} _.
Arguments install_exit {W F} _.
Arguments remove_exit {W F} _.
Arguments call_exit {W F} _.
Arguments flush_exit {W F} _.

Definition push_exit {F} (f : F) (stack : list F) (ok : bool) (after : list F) :=
  (length stack <= exit_capacity)%nat /\ ok = Nat.ltb (length stack) exit_capacity /\
    after = if ok then f :: stack else stack.

Lemma push_bounded {F} (f : F) stack ok after :
  push_exit f stack ok after -> (length after <= exit_capacity)%nat.
Proof.
  intros (Hbound & Hok & ->). destruct ok; last done.
  simpl. apply Nat.ltb_lt. by symmetry.
Qed.

Inductive installed := Neither | FirstOnly | Both.
Definition count_registered done : Z :=
  match done with Neither => 0 | FirstOnly => 1 | Both => 2 end.

Section LowLevel.
  Context {W F : Type}.
  Variable ops : exit_model W F.
  Implicit Types (f g : F) (w after : W) (fs : list F).

  (* A serialized profile for registration. No other producer or
     finalizer may intervene in the state represented by a single call. *)
  Definition registration f w ok after :=
    install_exit ops f w ok after /\ registration_open ops after /\
      push_exit f (exit_stack ops w) ok (exit_stack ops after).

  Definition register_pair f g w done after :=
    match done with
    | Neither => registration f w false after
    | FirstOnly => exists mid, registration f w true mid /\ registration g mid false after
    | Both => exists mid, registration f w true mid /\ registration g mid true after
    end.

  Lemma rejected_full f w after :
    registration f w false after ->
    length (exit_stack ops w) = exit_capacity /\ exit_stack ops after = exit_stack ops w.
  Proof.
    intros (_ & _ & Hbound & Hfull & Hafter). symmetry in Hfull.
    apply Nat.ltb_ge in Hfull. split; last done. lia.
  Qed.

  Lemma pair_stack f g w done after :
    register_pair f g w done after ->
    exit_stack ops after =
      match done with
      | Neither => exit_stack ops w
      | FirstOnly => f :: exit_stack ops w
      | Both => g :: f :: exit_stack ops w
      end.
  Proof.
    destruct done.
    - by intros (_ & _ & _ & _ & ->).
    - by intros (mid & (_ & _ & _ & _ & Hf) & _ & _ & _ & _ & ->); rewrite Hf.
    - by intros (mid & (_ & _ & _ & _ & Hf) & _ & _ & _ & _ & ->); rewrite Hf.
  Qed.

  Lemma pair_count f g w done after :
    register_pair f g w done after ->
    Z.of_nat (length (exit_stack ops after)) =
      (Z.of_nat (length (exit_stack ops w)) + count_registered done)%Z.
  Proof. intros Hpair. rewrite (pair_stack _ _ _ _ _ Hpair). destruct done; simpl; lia. Qed.

  (* The lock is released before invoking each removed function.
     The safe callback profile leaves registration storage alone. *)
  Definition pop_exit f w after :=
    exit_stack ops w = f :: exit_stack ops after /\ remove_exit ops f w after.

  Definition invoke_exit f w after :=
    call_exit ops f w after /\ exit_stack ops after = exit_stack ops w.

  Definition finish_exit w after :=
    flush_exit ops w after /\ exit_stack ops after = [].

  Fixpoint drain_from fs w after : Prop :=
    match fs with
    | [] => exit_stack ops w = [] /\ finish_exit w after
    | f :: rest => exists unlocked returned,
        pop_exit f w unlocked /\ invoke_exit f unlocked returned /\ drain_from rest returned after
    end.

  Definition drain w after := drain_from (exit_stack ops w) w after.

  Lemma drain_exact fs w after :
    drain_from fs w after -> exit_stack ops w = fs /\ exit_stack ops after = [].
  Proof.
    revert w. induction fs as [|f fs IH]; intros w Hsteps.
    - by destruct Hsteps as (Hempty & _ & Hafter).
    - destruct Hsteps as (unlocked & returned & [Hpop _] & [_ Hsame] & Hrest).
      destruct (IH _ Hrest) as [Hfs Hafter]. by rewrite Hpop -Hsame Hfs.
  Qed.

  Lemma drained w after :
    drain w after -> exit_stack ops after = [].
  Proof. intros Hdrain. exact (proj2 (drain_exact _ _ _ Hdrain)). Qed.

  Lemma reverse_pair f g w ready after :
    register_pair f g w Both ready -> drain ready after ->
    exists first second third rest,
      pop_exit g ready first /\ invoke_exit g first second /\
      pop_exit f second third /\ invoke_exit f third rest /\
      drain_from (exit_stack ops w) rest after.
  Proof.
    intros Hpair. rewrite /drain (pair_stack _ _ _ _ _ Hpair) /=.
    intros (a & b & H1 & H2 & c & d & H3 & H4 & Hdrain). by exists a, b, c, d.
  Qed.
End LowLevel.
