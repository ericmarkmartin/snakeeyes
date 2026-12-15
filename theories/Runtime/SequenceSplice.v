From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects OnError Indexed SequenceStorage
  SequenceProducts Slices.
Import ListNotations.

Section Positions.
  Context {O : Type}.
  Implicit Types (xs ys : list O) (i j : Z).

  Lemma partition xs i j :
    firstn (low xs i) xs ++ segment xs i j ++ skipn (high xs i j) xs = xs.
  Proof.
    rewrite /segment.
    have Hsuffix : skipn (high xs i j) xs =
      skipn (high xs i j - low xs i) (skipn (low xs i) xs).
    { rewrite skipn_skipn. f_equal. rewrite /high. lia. }
    by rewrite Hsuffix !firstn_skipn.
  Qed.

  Lemma removed_member xs i j y :
    y ∈ segment xs i j -> y ∈ xs.
  Proof.
    intros Hy. rewrite -(partition xs i j) !elem_of_app. tauto.
  Qed.

  Lemma splice_member xs i j ys y :
    y ∈ splice xs i j ys -> y ∈ xs \/ y ∈ ys.
  Proof.
    rewrite /splice !elem_of_app. intros Hin. rewrite -(partition xs i j) !elem_of_app. tauto.
  Qed.

  Lemma splice_back xs i j : splice xs i j (segment xs i j) = xs.
  Proof. exact (partition xs i j). Qed.

  Lemma whole xs i j ys :
    (i <= 0)%Z -> (Z.of_nat (length xs) <= j)%Z ->
    segment xs i j = xs /\ splice xs i j ys = ys.
  Proof.
    intros Hi Hj.
    have Hlo : low xs i = 0 by rewrite /low; lia.
    have Hhi : high xs i j = length xs by rewrite /high /low; lia.
    rewrite /segment /splice Hhi Hlo Nat.sub_0_r /=. by rewrite firstn_all skipn_all app_nil_r.
  Qed.

  Lemma backwards xs i j :
    (j <= i)%Z ->
    segment xs i j = [] /\ splice xs i j [] = xs.
  Proof.
    intros Hij. have Hempty : segment xs i j = [].
    { rewrite /segment. replace (high xs i j - low xs i) with 0; first done.
      rewrite /high /low. lia. }
    split; first done. by rewrite -Hempty splice_back.
  Qed.
End Positions.

Section Model.
  Context {W O E : Type}.
  Variable table : array_model W O E.

  (* Restore the canonical list first. Drop the displaced references
     in reverse order, threading the callback effects through the stack. *)
  Definition release_stack xs :=
    release_all (λ x (_ : option E), release_item table x) (rev xs) None.

  Lemma stack_nil w after : release_stack [] w after <-> after = w.
  Proof. done. Qed.
  Lemma stack_one x w after : release_stack [x] w after <-> release_item table x w after.
  Proof.
    split; first by intros (mid & Hdrop & ->).
    intros Hdrop. by exists after.
  Qed.
  Lemma stack_app xs ys w after :
    release_stack (xs ++ ys) w after <->
      exists mid, release_stack ys w mid /\ release_stack xs mid after.
  Proof. by rewrite /release_stack rev_app_distr release_append. Qed.

  Variable base : slice_model W O E.
  Variable source : O -> O -> effect W (list O) E.

  (* Other slice operations retain their own implementations. The fast
     source profile requires no extra cleanup effects on a temporary. *)
  Definition specialize : slice_model W O E := {|
    arrays := table; new_slice := new_slice base; is_slice := is_slice base;
    exact_tuple := exact_tuple base; copy_segment := copy_segment base;
    subscript := subscript base; assign_slice := assign_slice base;
    prepare := source;
    resize_error _ := index_failure table Indexed.ResizeFailed;
    cleanup := release_stack
  |}.
End Model.

Section Storage.
  Context `{Countable Id} {E : Type}.
  Variable ops : sequence_effects Id E.
  Local Notation table := (storage_arrays ops).
  Implicit Types (g : sequence_world Id) (xs ys : list Id) (i j : Z).

  Lemma removed_live g xs i j :
    items_live g xs -> items_live g (rev (segment xs i j)).
  Proof.
    intros Hxs. apply reverse_live. intros z Hz. apply Hxs. by eapply removed_member.
  Qed.

  Lemma spliced_live g xs i j ys :
    items_live g xs -> items_live g ys -> items_live g (splice xs i j ys).
  Proof.
    intros Hxs Hys z Hz. apply splice_member in Hz as [Hin|Hin]; auto.
  Qed.

  Lemma stack_drain xs g after :
    release_stack table xs g after <-> drain_items ops (rev xs) g after.
  Proof.
    rewrite /release_stack. induction (rev xs) as [|x rest IH] in g |- *.
    - split; [intros ->; constructor|by intros Hdrain; inversion Hdrain].
    - split.
      + intros (mid & Hdrop & Hrest). eapply Dropped; [exact Hdrop|by apply IH].
      + intros Hdrain. inversion Hdrain as [|? ? ? mid ? Hdrop Hrest]; subst.
        exists mid. split; [done|by apply IH].
  Qed.
End Storage.
