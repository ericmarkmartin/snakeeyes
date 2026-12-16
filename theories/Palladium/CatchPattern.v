From Stdlib Require Import List Bool ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Errors.
Import ListNotations.

(* Python checks the entire target before trying any class. A
   tuple member must itself be an exception class. The general C
   matching relation can additionally flatten nested tuples. *)
Section Classes.
  Context {W O E : Type}.
  Variable view : exception_view W O E.
  Variable w : W.

  Definition leaf_target x :=
    class_valid view w x /\ group_items view w x = None.

  Inductive catch_pattern : O -> list O -> Prop :=
    | Single x : leaf_target x -> catch_pattern x [x]
    | Flat x classes : group_items view w x = Some classes ->
        Forall leaf_target classes -> catch_pattern x classes.

  Lemma leaves_are_targets classes :
    Forall leaf_target classes ->
    Forall2 (targets view w) classes (map (fun x => [x]) classes).
  Proof.
    induction 1 as [|x xs [Hvalid _] Hrest IH]; constructor; [constructor|]; assumption.
  Qed.

  Lemma pattern_targets x classes :
    catch_pattern x classes -> targets view w x classes.
  Proof.
    intros [a [Ha _]|a xs Hgroup Hvalid]; first by constructor.
    have Hflatten : concat (map (fun x => [x]) xs) = xs.
    { clear Hgroup Hvalid. induction xs as [|b ys IH]; simpl; [done|by rewrite IH]. }
    rewrite -Hflatten. apply (TargetGroup _ _ _ xs); first done.
    by apply leaves_are_targets.
  Qed.

  Variable test : O -> bool.
  Hypothesis Htest : forall x, test x = true <-> class_valid view w x.

  Definition leaf_check x :=
    match group_items view w x with None => test x | Some _ => false end.

  Definition check_pattern x :=
    match group_items view w x with
    | None => if test x then Some [x] else None
    | Some xs => if forallb leaf_check xs then Some xs else None
    end.

  Lemma leaf_check_exact x : leaf_check x = true <-> leaf_target x.
  Proof.
    unfold leaf_target, leaf_check. rewrite -(Htest x).
    destruct (group_items view w x); intuition discriminate.
  Qed.

  Lemma all_leaves_exact xs : forallb leaf_check xs = true <-> Forall leaf_target xs.
  Proof.
    rewrite forallb_forall Forall_forall.
    split; intros Hall y Hy; by apply leaf_check_exact, Hall.
  Qed.

  Theorem check_pattern_exact x classes :
    check_pattern x = Some classes <-> catch_pattern x classes.
  Proof.
    split.
    - unfold check_pattern. destruct (group_items view w x) as [xs|] eqn:Hgroup.
      + destruct (forallb leaf_check xs) eqn:Hvalid; last discriminate.
        intros [= <-]. apply Flat; first done. by apply all_leaves_exact.
      + destruct (test x) eqn:Hvalid; last discriminate.
        intros [= <-]. apply Single. split; last done. by apply Htest.
    - intros [a [Ha Hag]|a xs Ha Hvalid]; unfold check_pattern.
      + apply Htest in Ha. by rewrite Hag Ha.
      + apply all_leaves_exact in Hvalid. by rewrite Ha Hvalid.
  Qed.

  Lemma invalid_member x xs y :
    group_items view w x = Some xs -> In y xs -> ~ leaf_target y -> check_pattern x = None.
  Proof.
    intros Hgroup Hy Hbad. unfold check_pattern. rewrite Hgroup.
    destruct (forallb leaf_check xs) eqn:Hvalid; last done.
    exfalso. apply Hbad, leaf_check_exact. by apply (proj1 (forallb_forall _ _) Hvalid).
  Qed.

  Lemma reject_nested x xs y ys :
    group_items view w x = Some xs -> In y xs ->
    group_items view w y = Some ys -> check_pattern x = None.
  Proof.
    intros Hx Hy Htuple. apply (invalid_member x xs y Hx Hy).
    intros [_ Hnone]. rewrite Htuple in Hnone. discriminate.
  Qed.
End Classes.
