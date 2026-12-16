From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionLower
  ExpressionFrame Block Flow FlowRuns DescriptorLower DescriptorCheck.

(* Lower every read, including reads nested inside argument expressions,
   branch tests and later statements. Preserve the code object and its
   immutable, already allocated constant and name pools. *)
Fixpoint lower_reads {Name} (slot : nat) (path : Flow.script Name) : Flow.script Name :=
  match path with
  | Flow.Finish (Expr.Return e) => Flow.Finish (Expr.Return (lower_getattr slot e))
  | Flow.Save x e tail => Flow.Save x (lower_getattr slot e) (lower_reads slot tail)
  | Flow.Decide test yes no =>
      Flow.Decide (lower_getattr slot test) (lower_reads slot yes) (lower_reads slot no)
  end.

Definition lower_access {Name Id} slot (b : Flow.routine Name Id) :=
  Flow.Routine (Flow.identity b) (Flow.parameters b) (Flow.table b)
    (lower_reads slot (Flow.entry b)).

Section Syntax.
  Context `{EqDecision Name}.
  Variable slot : nat.
  Local Notation lower := (lower_reads (Name:=Name) slot).
  Local Lemma emitted_pair {A B C} (x : option A) (y : option B) (f : A -> B -> C) :
    is_Some (x ≫= λ v, f v <$> y) <-> is_Some x ∧ is_Some y.
  Proof.
    destruct x; [cbn [mbind option_bind]; rewrite fmap_is_Some|];
      naive_solver.
  Qed.
  Local Lemma emitted_triple {A B C D} (x : option A) (y : option B) (z : option C)
      (f : A -> B -> C -> D) :
    is_Some (x ≫= λ v, y ≫= λ u, f v u <$> z) <-> is_Some x ∧ is_Some y ∧ is_Some z.
  Proof.
    destruct x; [cbn [mbind option_bind]; rewrite emitted_pair|];
      naive_solver.
  Qed.

  Lemma reads_emit scope path :
    slot < constant_count scope ->
    is_Some (emit_flow scope (lower path)) <-> is_Some (emit_flow scope path).
  Proof.
    induction path as [[e]|x e tail IH|test yes IHy no IHn] in scope |- *;
      intros Hslot; cbn [lower_reads emit_flow lower_return].
    - rewrite !fmap_is_Some. by apply emit_getattr.
    - rewrite !emitted_pair (emit_getattr slot scope e Hslot) IH //.
    - rewrite !emitted_triple (emit_getattr slot scope test Hslot) IHy // IHn //.
  Qed.

  Theorem access_emits {Id} (body : Flow.routine Name Id) xs :
    slot < length (constants (Flow.table body)) ->
    is_Some (lower_routine (lower_access slot body) xs) <-> is_Some (lower_routine body xs).
  Proof.
    intros Hslot. unfold lower_routine, emit_routine.
    cbn [lower_access Flow.parameters Flow.entry]. case_bool_decide; last done.
    apply reads_emit. done.
  Qed.
End Syntax.

Section Meaning.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable lookup : Id -> Id -> effect W Id Id.
  Variable slot : nat.
  Variable service : Id.
  Hypothesis implements : ∀ x n w r t,
    call_object api service [x;n] w r t <-> lookup x n w r t.
  Local Notation source := (with_lookup api lookup).

  Lemma evaluate_reads table mode (path : Flow.script Name) locals w post :
    constants table !! slot = Some service ->
    evaluate_flow api boolean table mode (lower_reads slot path) locals w post <->
      evaluate_flow source boolean table mode path locals w post.
  Proof.
    intros Hslot.
    pose proof (evaluate_getattr (Name:=Name) api lookup table slot service Hslot implements) as He.
    induction path as [[e]|x e tail IH|test yes IHy no IHn] in locals,w |- *;
      cbn [lower_reads evaluate_flow evaluate_return]; rewrite He.
    - done.
    - apply evaluate_continues. intros v t. apply IH.
    - apply evaluate_continues. intros v t.
      destruct (branch_bit boolean v) as [[|]|]; [apply IHy|apply IHn|done].
  Qed.

  Theorem access_execution (body : Flow.routine Name Id) xs w r t :
    constants (Flow.table body) !! slot = Some service ->
    flow_execution (lower_access slot body) api boolean xs w r t <->
      flow_execution body source boolean xs w r t.
  Proof.
    intros Hslot. rewrite /flow_execution (access_emits slot body xs (lookup_lt_Some _ _ _ Hslot)).
    apply and_iff_compat_l. unfold evaluate_routine. apply evaluate_reads. done.
  Qed.
End Meaning.
