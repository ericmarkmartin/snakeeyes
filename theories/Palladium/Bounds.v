From Stdlib Require Import Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Language Budget.

(* Counts completed machine instructions. The time a runtime spends
   inside a callback or a length operation is outside this measure. *)
Fixpoint depth {F} (c : code F) : nat :=
  match c with
  | Copy _ k | Call _ _ k | BindLength _ k | BindItem _ _ k => S (depth k)
  | IfZero _ yes no => S (Nat.max (depth yes) (depth no))
  | TryCall _ _ yes no => S (Nat.max (depth yes) (S (depth no)))
  | ReturnLength _ | ReturnConstant _ | ReturnScalar _ | RaiseLocal _ => 1
  end.

Definition remaining {Id F} (p : process Id F) : nat :=
  match p with
  | InFrame _ _ c => depth c
  | Finished _ => 0
  | Catching _ _ _ no => S (depth no)
  end.

Section Bounds.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation L := (palladium m).
  Local Notation steps := (nsteps (Λ := L)).
  Local Notation run := (rtc (erased_step (Λ := L))).

  Lemma transition_decreases p σ q τ :
    transition m p σ q τ -> remaining q < remaining p.
  Proof.
    intros H. destruct H; simpl; try lia.
    - destruct r; simpl; lia.
    - destruct r; simpl; lia.
    - unfold branch. destruct (decide _); simpl; lia.
    - destruct r; simpl; lia.
    - destruct r; simpl; lia.
  Qed.

  Lemma one_instruction p σ κ ρ :
    step (Λ := L) ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ transition m p σ q τ.
  Proof.
    intros [e1 σ1 e2 σ2 forks prefix suffix He -> (-> & -> & Hstep)].
    destruct prefix as [|a prefix]; simpl in He.
    - injection He as -> <- <-. by exists e2, σ2.
    - injection He as _ Hcontra _. by destruct prefix.
  Qed.

  Lemma instructions_counted : counted L remaining.
  Proof.
    intros p σ κ q τ forks [-> [-> Hstep]]. split; first done. split; first done.
    by eapply transition_decreases.
  Qed.

  Theorem prefix_bound n p σ κ ρ :
    steps n ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ n + remaining q <= remaining p.
  Proof. apply (counted_prefix L remaining instructions_counted). Qed.

  Lemma safe_suffix p σ φ :
    adequate (Λ := L) NotStuck p σ φ ->
    ∀ budget q τ, remaining q <= budget -> run ([p],σ) ([q],τ) ->
    ∃ k v υ, k <= remaining q ∧ steps k ([q],τ) [] ([Finished v],υ) ∧ φ v υ.
  Proof. apply (counted_suffix L remaining instructions_counted). Qed.

  (* Every prefix extends to a permitted result within the original
     budget, even for a relation with many possible successors. *)
  Theorem complete_prefix p σ φ n κ ρ :
    adequate (Λ := L) NotStuck p σ φ ->
    steps n ([p],σ) κ ρ ->
    ∃ k v υ, n + k <= remaining p ∧ steps k ρ [] ([Finished v],υ) ∧ φ v υ.
  Proof. apply (counted_completion L remaining instructions_counted). Qed.

  Corollary safe_completion p σ φ :
    adequate (Λ := L) NotStuck p σ φ ->
    ∃ k v υ, k <= remaining p ∧ steps k ([p],σ) [] ([Finished v],υ) ∧ φ v υ.
  Proof.
    intros Hsafe. apply (safe_suffix p σ φ Hsafe (remaining p)); done.
  Qed.
End Bounds.
