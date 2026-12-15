From Stdlib Require Import Bool ssreflect.
From stdpp Require Import base.

(* A checker needs a report for each reachable branch. An unreachable
   branch can be rejected without affecting the enclosing program. *)
Section Paths.
  Context {A : Type}.
  Variable merge : A -> A -> A.

  Definition merge_branches (yes no : option A) :=
    match yes, no with
    | Some a, Some b => Some (merge a b)
    | _, _ => None
    end.

  Definition combine_paths (normal failure : bool) yes no :=
    match normal, failure with
    | true, true => merge_branches yes no
    | true, false => yes
    | false, true => no
    | false, false => None
    end.

  Lemma combined_paths_cover (R : A -> A -> Prop) normal failure yes no r :
    (∀ a, R a a) -> (∀ a b, R a (merge a b) ∧ R b (merge a b)) ->
    combine_paths normal failure yes no = Some r ->
    (normal = true -> ∃ a, yes = Some a ∧ R a r) ∧
    (failure = true -> ∃ b, no = Some b ∧ R b r).
  Proof.
    intros Hrefl Hmerge. destruct normal, failure; simpl.
    - destruct yes as [a|], no as [b|]; try discriminate. intros [= <-].
      split; intros _; [exists a|exists b]; split; try done; apply Hmerge.
    - intros ->. split; last done. intros _. exists r. split; [done|by apply Hrefl].
    - intros ->. split; first done. intros _. exists r. split; [done|by apply Hrefl].
    - discriminate.
  Qed.
End Paths.
