From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text ParseArgs.

(* Object arguments in vgetargskeywords. The parser saves the initial
   number of dictionary entries. A hit decrements the local counter.
   Changes to the actual dictionary need not change that counter. *)
Inductive diagnostic :=
  | Problem (why : problem)
  | Leftovers (names : list text).

Inductive code (O : Type) :=
  | Done
  | Error (why : diagnostic)
  | Positional (item : O) (rest : code O)
  | Skip (rest : code O)
  | Lookup (key : text) (write : bool) (miss hit : code O).
Arguments Done {O}.
Arguments Error {O} _.
Arguments Positional {O} _ _.
Arguments Skip {O} _.
Arguments Lookup {O} _ _ _ _.

Section Compile.
  Context {O : Type}.
  Implicit Types (names used : list text) (args : list O).

  (* Duplicate checks also use the current dictionary and own their
     results temporarily, but never write an output. *)
  Fixpoint duplicates names used : code O :=
    match used with
    | [] => Error (Leftovers names)
    | [] :: rest => duplicates names rest
    | key :: rest => Lookup key false (duplicates names rest) (Error (Problem DuplicateArgument))
    end.

  Definition leftover names used remaining : code O :=
    match remaining with 0 => Done | S _ => duplicates names used end.

  Fixpoint bind names pending need room args remaining used {struct pending} : code O :=
    match pending with
    | [] => leftover names used remaining
    | key :: rest =>
        match args with
        | x :: tail =>
            match room with
            | 0 => Error (Problem WrongCount)
            | S n => Positional x (bind names rest (Nat.pred need) n tail remaining (used ++ [key]))
            end
        | [] =>
            let absent :=
              match need, remaining with
              | S _, _ => Error (Problem (if key is [] then WrongCount else MissingArgument))
              | 0, 0 => Done
              | 0, S _ => Skip (bind names rest 0 (Nat.pred room) [] remaining used)
              end in
            match key, remaining with
            | [], _ | _, 0 => absent
            | _, S n => Lookup key true absent
                (bind names rest (Nat.pred need) (Nat.pred room) [] n used)
            end
        end
    end.

  Definition compile p names args remaining :=
    if (length args + remaining <=? length names)%nat
    then bind names names (required p) (positional p) args remaining []
    else Error (Problem WrongCount).

  Fixpoint space (task : code O) :=
    match task with
    | Done | Error _ => 0
    | Positional _ rest | Skip rest => S (space rest)
    | Lookup _ keep miss hit =>
        Nat.max (space miss) (if keep then S (space hit) else space hit)
    end.

  Lemma no_duplicate_writes names used : space (duplicates names used) = 0.
  Proof.
    induction used as [|[|b key] rest IH]; first done.
    - exact IH.
    - by simpl; rewrite IH.
  Qed.

  Lemma bind_space names pending need room args remaining used :
    space (bind names pending need room args remaining used) <= length pending.
  Proof.
    revert need room args remaining used.
    induction pending as [|key rest IH]; intros need room args remaining used.
    - destruct remaining; first done. simpl. by rewrite no_duplicate_writes.
    - destruct args as [|x tail].
      + have Hskip := IH 0 (Nat.pred room) [] remaining used.
        have Hhit := IH (Nat.pred need) (Nat.pred room) [] (Nat.pred remaining) used.
        destruct key,need,remaining; simpl in *; lia.
      + destruct room; simpl; first lia. apply le_n_S, IH.
  Qed.

  Theorem enough p names args remaining :
    space (compile p names args remaining) <= length names.
  Proof.
    rewrite /compile. destruct (_ <=? _)%nat; [apply bind_space|simpl;lia].
  Qed.
End Compile.

(* Only positional reads need an input capability. Dictionary hits
   obtain theirs from the lookup itself. *)
Section Inputs.
  Context {O : Type}.
  Variable eligible : O -> Prop.

  Fixpoint admissible (task : code O) :=
    match task with
    | Done | Error _ => True
    | Skip next => admissible next
    | Positional x next => eligible x /\ admissible next
    | Lookup _ _ miss hit => admissible miss /\ admissible hit
    end.

  Lemma duplicate_inputs names used : admissible (duplicates names used).
  Proof.
    induction used as [|[|b key] rest IH]; simpl; by auto.
  Qed.

  Lemma bind_inputs names pending need room args remaining used :
    Forall eligible args -> admissible (bind names pending need room args remaining used).
  Proof.
    revert need room args remaining used.
    induction pending as [|key rest IH]; intros need room args remaining used Hall.
    - destruct remaining; first done. apply duplicate_inputs.
    - destruct args as [|x tail].
      + destruct key,need,remaining; simpl; repeat split; by apply IH.
      + inversion Hall; subst. destruct room; first done. split; first done. by apply IH.
  Qed.

  Theorem compile_inputs p names args remaining :
    Forall eligible args -> admissible (compile p names args remaining).
  Proof.
    rewrite /compile. destruct (_ <=? _)%nat; first apply bind_inputs. done.
  Qed.
End Inputs.
