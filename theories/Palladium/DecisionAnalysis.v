From Stdlib Require Import Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Language Decision DecisionScope Analysis.

(* A test can refine the environment differently on its two exits.
   None for an exit certifies that the test cannot take that path.
   None for an entire query means that analysis could not verify it. *)
Record prediction (A : Type) := Predict {
  when_true : option A;
  when_false : option A;
  when_error : bool
}.
Arguments Predict {A} _ _ _.
Arguments when_true {A} _.
Arguments when_false {A} _.
Arguments when_error {A} _.

Definition chosen {A} (p : prediction A) (b : bool) :=
  if b then when_true p else when_false p.
Definition possible {A} (p : prediction A) b := is_Some (chosen p b).
Definition fails {A} (p : prediction A) := Report None (when_error p).
Definition no_result := Report None false.

Definition analyze_exit {A} (f : A -> option report) (path : option A) :=
  match path with Some a => f a | None => Some no_result end.

Definition merge_exits err yes no : option report :=
  match yes, no with
  | Some a, Some b => Some (add_error err (join_report a b))
  | _, _ => None
  end.

Section Inference.
  Context {A Label F : Type}.
  Variable inspect : Label -> nat -> A -> option (prediction A).
  Variable leaf : code F -> A -> option report.

  Fixpoint infer_decision (tree : decision Label F) (a : A) : option report :=
    match tree with
    | ThenRun body => leaf body a
    | IfObject test i yes no =>
        match inspect test i a with
        | None => None
        | Some p =>
            merge_exits (when_error p)
              (analyze_exit (infer_decision yes) (when_true p))
              (analyze_exit (infer_decision no) (when_false p))
        end
    end.

  Definition analyze_decision locals registers tree a :=
    if check_decision locals registers tree then infer_decision tree a else None.
End Inference.

Lemma include_transitive a b c :
  included a b -> included b c -> included a c.
Proof. unfold included. firstorder. Qed.

Lemma merged_exits {A} (p : prediction A) yes no r :
  merge_exits (when_error p) yes no = Some r ->
  exceptional (fails p) = true -> exceptional r = true.
Proof.
  destruct yes, no; try discriminate. intros [= <-]. simpl. intros ->. done.
Qed.

Lemma selected_exit {A} (p : prediction A) (b : bool) yes no r :
  merge_exits (when_error p) yes no = Some r ->
  ∃ a, (if b then yes else no) = Some a ∧ included a r.
Proof.
  destruct yes as [u|], no as [v|]; try discriminate. intros [= <-].
  destruct (covered_by_join u v) as [Hu Hv].
  destruct b; [exists u|exists v]; split; try done.
  - exact (include_transitive _ _ _ Hu (added_error _ _)).
  - exact (include_transitive _ _ _ Hv (added_error _ _)).
Qed.
