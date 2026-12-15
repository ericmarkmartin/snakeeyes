From Stdlib Require Import Bool ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Analysis FrameAnalysis FrameFacts Identity ListEdits
  PairAnalysis PairFacts.

Section Read.
  Context {Id : Type}.
  Implicit Types (items : list Id) (receivers : duo Id) (op : list_edit side).

  Lemma read_class items info n : predicts_count items (stored_count info) ->
    match classify_read info n with
    | InBounds => is_Some (at_index items n)
    | OutOfRange => at_index items n = None
    | MayFailRead => True
    end.
  Proof.
    rewrite /classify_read /at_index. destruct (Z.ltb n 0); first done.
    destruct (stored_count info) as [d|]; last done.
    intros Hlen. simpl in Hlen. subst d.
    destruct (Nat.ltb (Z.to_nat n) (length items)) eqn:Hlt.
    - apply Nat.ltb_lt in Hlt. apply List.nth_error_Some in Hlt.
      by apply not_eq_None_Some.
    - apply Nat.ltb_ge in Hlt. by apply List.nth_error_None.
  Qed.

  Lemma edit_paths_covered receivers items info op a b r :
    predicts_count items (stored_count info) ->
    edit_paths op info a b = Some r ->
    match edit_items (pick receivers) op items with
    | Some _ => ∃ p, a = Some p ∧ included p r
    | None => ∃ p, b = Some p ∧ included p r
    end.
  Proof.
    intros Hcount. rewrite /edit_paths /edit_access.
    destruct op as [s|n s|n s|]; simpl; try (intros ->; exists r; split; [done|by split]).
    have Hclass := read_class _ _ n Hcount. destruct (classify_read info n).
    - destruct Hclass as [x ->]. simpl. intros ->. exists r. split; first done. by split.
    - rewrite Hclass /=. intros ->. exists r. split; first done. by split.
    - intros Hj. destruct (path_coverage _ _ _ _ _ Hj) as [Ha Hb].
      destruct (at_index items n); [by apply Ha|by apply Hb].
  Qed.
End Read.
