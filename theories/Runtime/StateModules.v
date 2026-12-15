From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Effects Modules ModuleDef.
Import ListNotations.
Local Open Scope Z_scope.

Inductive operation := Adding | Removing.
Inductive hazard :=
  | NullDefinition | DuplicateModule | InvalidIndex
  | MissingTable | OutOfRange.

(* The table belongs to the current interpreter. A missing table differs
   from an allocated empty list. Each None entry represents Py_None. *)
Record registry (W O D E : Type) := {
  ids : numbering W D;
  objects : module_model W O D E;
  table : W -> option (list (option O));
  same : forall x y : O, {x = y} + {x <> y};
  allocate : nat -> effect W unit E;
  replace : nat -> option O -> W -> W -> Prop;
  reject_slots : operation -> W -> E -> W -> Prop
}.
Arguments ids {W O D E} _.
Arguments objects {W O D E} _.
Arguments table {W O D E} _.
Arguments same {W O D E} _.
Arguments allocate {W O D E} _.
Arguments replace {W O D E} _.
Arguments reject_slots {W O D E} _.

Fixpoint put {A} (n : nat) (x : A) (xs : list A) :=
  match n, xs with
  | _, [] => []
  | O, _ :: rest => x :: rest
  | S k, y :: rest => y :: put k x rest
  end.

Lemma put_same {A} n (x default : A) xs :
  (n < length xs)%nat -> nth n (put n x xs) default = x.
Proof.
  revert xs. induction n; intros [|y ys] H; simpl in *; try lia.
  - reflexivity.
  - apply IHn. lia.
Qed.

Lemma pad {A} n count (xs : list (option A)) :
  nth n (xs ++ repeat None count) None = nth n xs None.
Proof.
  revert n. induction xs as [|x xs IH].
  - induction count as [|k IH]; intros [|n]; simpl; auto. specialize (IH n). destruct n; exact IH.
  - intros [|n]; simpl; auto.
Qed.

Section Operations.
  Context {W O D E : Type}.
  Variable m : registry W O D E.
  Let numbers := ids m.

  Definition entries w := match table m w with None => [] | Some xs => xs end.
  Definition position d w := Z.to_nat (index numbers w d).
  Definition resident d w := nth (position d w) (entries w) None.

  Definition find d w :=
    if has_slots numbers d || (index numbers w d <=? 0)
    then None else resident d w.

  (* Slot-bearing definitions lead to a Python exception for both
     mutations, even for an index that has no table entry. The other
     guards exclude fatal errors and the invalid zero-index assertion. *)
  Definition add_hazard x def w :=
    match def with
    | None => Some NullDefinition
    | Some d =>
        if has_slots numbers d then None else
        if index numbers w d <=? 0 then Some InvalidIndex else
        match resident d w with
        | Some y => if same m x y then Some DuplicateModule else None
        | None => None
        end
    end.

  Definition remove_hazard d w :=
    if has_slots numbers d then None else
    if index numbers w d <=? 0 then Some InvalidIndex else
    match table m w with
    | None => Some MissingTable
    | Some xs =>
        if Nat.ltb (position d w) (length xs) then None else Some OutOfRange
    end.

  Definition admissible d x w :=
    add_hazard x (Some d) w = None /\
    (has_slots numbers d = true \/
     exists ns state, modules (objects m) w x = Some (ModuleData ns (Some d) state)).

  (* A failed append leaves already installed padding in place. *)
  Definition grow d : effect W unit E :=
    fun w out after =>
      let size := S (position d w) in
      let old := entries w in
      if Nat.leb size (length old) then succeed tt w out after
      else let extra := (size - length old)%nat in
        allocate m size w out after /\ index numbers after d = index numbers w d /\
        match out with
        | Returned _ => table m after = Some (old ++ repeat None extra)
        | Raised _ => table m after = table m w \/
            exists n, (n < extra)%nat /\ table m after = Some (old ++ repeat None n)
        end.

  (* First replace the list cell and transfer a strong reference into
     it. Releasing the displaced module can reenter and replace or clear
     this same cell. No such callback is needed for the None sentinel. *)
  Definition store d value : effect W unit E :=
    fun w out after =>
      let k := position d w in
      out = Returned tt /\ (k < length (entries w))%nat /\
      exists mid, replace m k value w mid /\
        index numbers mid d = index numbers w d /\
        table m mid = Some (put k value (entries w)) /\
        match resident d w with
        | None => after = mid
        | Some x => release_value (objects m) x None mid after
        end.

  Definition add d x : effect W unit E :=
    if has_slots numbers d then reject (reject_slots m Adding)
    else chain (grow d) (fun _ => store d (Some x)).

  Definition remove d : effect W unit E :=
    if has_slots numbers d then reject (reject_slots m Removing)
    else store d None.

  Lemma growth d w after :
    grow d w (Returned tt) after ->
    index numbers after d = index numbers w d /\ resident d after = resident d w.
  Proof.
    unfold grow. destruct (Nat.leb _ _) eqn:Hroom.
    - intros [_ ->]. auto.
    - intros [_ [Hi Htable]]. split; [assumption|].
      unfold resident, position. rewrite Hi. unfold entries at 1. rewrite Htable. apply pad.
  Qed.

  Lemma updated d value w after :
    store d value w (Returned tt) after ->
    exists mid, index numbers mid d = index numbers w d /\ resident d mid = value /\
      match resident d w with
      | None => after = mid
      | Some x => release_value (objects m) x None mid after
      end.
  Proof.
    intros [_ [Hrange [mid [_ [Hi [Ht Hdrop]]]]]].
    exists mid. split; [assumption|]. split; [|assumption].
    unfold resident, entries, position. rewrite Ht, Hi. apply put_same. exact Hrange.
  Qed.

  Lemma vacant_add d x w after :
    admissible d x w -> find d w = None ->
    add d x w (Returned tt) after -> find d after = Some x.
  Proof.
    intros [Hsafe _] Hvacant.
    unfold add, find, add_hazard in *.
    destruct (has_slots numbers d); [intros [e [Hbad _]]; discriminate|].
    destruct (index numbers w d <=? 0) eqn:Hpos; [discriminate|].
    rewrite chain_returned. intros [[] [ready [Hg Hstore]]].
    destruct (growth _ _ _ Hg) as [Hi Hr].
    destruct (updated _ _ _ _ Hstore) as [mid [Hj [Hseen Hend]]].
    simpl in Hvacant. rewrite Hr, Hvacant in Hend. subst after.
    rewrite Hj, Hi, Hpos. exact Hseen.
  Qed.

  Lemma removed d w after :
    remove d w (Returned tt) after ->
    exists mid, find d mid = None /\
      (after = mid \/ exists x, release_value (objects m) x None mid after).
  Proof.
    unfold remove. destruct (has_slots numbers d) eqn:Hslots.
    - intros [e [Hbad _]]. discriminate.
    - intros H. destruct (updated _ _ _ _ H) as [mid [Hi [Hnone Hdrop]]].
      exists mid. split.
      + unfold find. rewrite Hslots, Hnone. destruct (_ || _); reflexivity.
      + destruct (resident d w); eauto.
  Qed.
End Operations.
