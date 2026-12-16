From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionOwnership Normalize NormalizeState
  RootCoverage.

Section Ledger.
  Context {Name Id : Type}.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Implicit Types (env : workspace Name (datum Id)) (stack : list (datum Id)).

  (* The transformed frame can hold extra locals even when an earlier
     value has already left the direct expression's operand stack. *)
  Definition tracks env stack :=
    covers (input_roots table env.*2) (active_roots table inputs stack).

  Lemma tracks_name env stack i x :
    name_ids (name_literals table) !! i = Some x ->
    tracks env stack -> tracks env (ObjectValue x::stack).
  Proof.
    intros Hi Htracked y Hy. change (y ∈ x :: active_roots table inputs stack) in Hy.
    apply elem_of_cons in Hy as [->|Hy]; last by apply Htracked.
    apply elem_of_app. left. apply elem_of_app. right. by eapply list_elem_of_lookup_2.
  Qed.

  Lemma tracks_store env stack args n v :
    tracks env (rev args ++ stack) ->
    tracks ((inr n,v)::env) (v::stack).
  Proof.
    intros Htracked y Hy.
    change (y ∈ pool_roots table ++ value_roots v ++ stack_roots env.*2).
    rewrite /active_roots /= -app_assoc elem_of_app in Hy.
    destruct Hy as [Hy|Hy]; first by apply elem_of_app; right; apply elem_of_app; left.
    have Hmem : y ∈ input_roots table env.*2.
    { apply Htracked. rewrite /active_roots stack_roots_app -app_assoc.
      by apply elem_of_app; right. }
    apply elem_of_app in Hmem as [Hmem|Hmem]; first by apply elem_of_app; left.
    by apply elem_of_app; right; apply elem_of_app; right.
  Qed.
End Ledger.

Section Results.
  Context `{EqDecision Name} {Id : Type}.
  Implicit Types (stack : list (datum Id)).

  Definition saved_one stack : slot_relation Name (datum Id) nat (list (datum Id)) :=
    λ n env i after, ∃ v, after = v::stack ∧ stored n env i v.
  Definition saved_many k stack :
      slot_relation Name (datum Id) (list nat) (list (datum Id)) :=
    λ n env slots after, ∃ vs, length vs = k ∧ after = rev vs ++ stack ∧
      Forall2 (stored n env) slots vs.
End Results.
