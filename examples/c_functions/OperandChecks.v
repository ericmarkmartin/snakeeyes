From Stdlib Require Import PeanoNat.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  Block StoredSelect StoredExecution GetterHeap GetterProgram OperandProgram OperandLayout
  OperandProjected OperandPair OperandReentry.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  RetryBounds MixedPrograms NestedSafety OperandHistory OperandProjection OperandPairHistory
  OperandStorage.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.
Local Notation start w := ((w,[] : list nat),initial_c).
Local Notation mark := (tagged_exit (Id:=nat) ObjectValue).
Local Notation compact := (compact_pair handles symbols_here).
Local Notation lexical := (mixed_sample handles symbols_here).

Local Lemma pair_space abort w : capacity initial_c (operand_capacity abort w).
Proof. apply empty_capacity. by destruct w as [[|]|],abort; vm_compute. Qed.

(* A witness plus an exact history for every compact completion.
   Both sides use the same C state and the same generated methods. *)
Theorem checked_pair abort w :
  let pins := twice_needs abort w in
  let report := twice_result abort w in
  let final := (Replaced,twice_log abort w []) in
  with_pins pins abort w = Some (StoreSlots twice_slots) ∧
  (∃ slots τ, compact pins abort (start w) (slots,report) (final,τ)) ∧
  ∀ slots r t, compact pins abort (start w) (slots,r) t ->
    r = report ∧ t.1 = final ∧ preserved initial_c t.2 ∧
    paired handles symbols_here abort (start w) r t.
Proof.
  intros pins report final.
  have Hpick := proj1 (twice_minimum abort w). split; first done.
  split.
  - destruct (pair_selected handles symbols_here abort w [] initial_c methods_linked
      (pair_space abort w))
      as (ys & τ & H & _). by exists ys,τ.
  - intros slots r t H.
    pose post := (λ out u, out = mark r ∧ u = t).
    have Hlex : evaluate_block lexical Possible twice (sample_args abort) (start w) post.
    { apply (pair_selection handles symbols_here pins abort (start w)
        (StoreSlots twice_slots) Possible post methods_linked Hpick).
      by exists (slots,r),t. }
    apply (paired_runs handles symbols_here abort w [] initial_c post methods_linked)
      in Hlex as (τ & Hrun & Hp & Heq & <-).
    have Hr : r = report.
    { unfold report. destruct r, (twice_result abort w); try discriminate; by injection Heq as ->. }
    by subst r.
Qed.

(* Without the additional retained root the same generated calls
   lead to a different result. The unguarded release reactivates
   the descriptor, so the second use call never happens. *)
Theorem mixed_early_drop :
  (∃ code, with_pins [13] false (Installed false) = Some (KeepLexical code)) ∧
  (∃ slots τ, compact [14;13] false (start (Installed false)) (slots,Returned 2)
    ((Replaced,[13;13;14]),τ)) ∧
  ∃ τ, compact [13] false (start (Installed false)) (sample_args false,Raised 7)
      ((Replaced,[13;14]),τ) ∧ preserved initial_c τ ∧
    ¬ evaluate_block lexical Possible twice (sample_args false) (start (Installed false))
      (λ r _, r = Raised 7).
Proof.
  split; first apply lifetime_fallback. split.
  - exact (proj1 (proj2 (checked_pair false (Installed false)))).
  - have Hspace := empty_capacity 1 ltac:(by vm_compute).
    destruct (proj2 (operand_history handles symbols_here false (Installed false) [] initial_c
      methods_linked) Hspace) as (μ & Hfirst & Hp).
    have Hlink := preserved_link symbols_here _ _ methods_linked Hp.
    have Hzero := capacity_after _ _ _ Hp (capacity_down _ 0 _ (Nat.le_0_l _) Hspace).
    destruct (proj2 (operand_history handles symbols_here false (Installed true) [13;14] μ Hlink)
      Hzero) as (τ & Hsecond & Hq).
    apply (action_sample _ _ _ (sample_execution handles symbols_here false)) in Hfirst.
    apply (action_sample _ _ _ (sample_execution handles symbols_here false)) in Hsecond.
    exists τ. split.
    + exists (Returned 14),((Replaced,[13;14]),μ). split; first done.
      exists ((Installed true,[13;14]),μ),(sample_args false,Raised 7),((Replaced,[13;14]),τ).
      split; first done. split; last done. by exists (Raised 7),((Replaced,[13;14]),τ).
    + split; first by eapply preserved_trans.
      rewrite (paired_runs handles symbols_here _ _ _ _ _ methods_linked).
      by intros (u & _ & _ & Hbad).
Qed.
