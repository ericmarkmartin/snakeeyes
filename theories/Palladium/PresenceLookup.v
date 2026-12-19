From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Attributes Text Result Effects EffectTrace Interop
  Lookup FilteredLookup OptionalStatus BuiltinHasattr.
From SnakeEyes.Palladium Require Import TailService DescriptorPlan GetterHeap PresenceGraph.

Import Watched.

Module FieldTest.
  (* The owner has a data descriptor. During its first read the
     getter overwrites the class entry before returning itself.
     The receiver already has an instance field shadowed by it. *)
  Definition routes : attribute_model world nat nat nat := {|
    graph := heap;
    ancestors := λ _ _, [];
    descriptor := λ w d, DescriptorSlots
      (class_field (heap w) (λ _, []) d get_key)
      (class_field (heap w) (λ _, []) d set_key);
    plain_name := λ w _ n, payload strings w n;
    invoke_get := λ _ _ _ _ _ _, False;
    invoke_set := λ _ _ _ _ _ _ _, False;
    no_field := λ _ _ _ _ _, False;
    change_field := λ _ _ _ _ _ _, False;
    drop_replaced := λ _ _ _, False;
    general_read := λ _ _ _ _ _, False;
    general_write := λ _ _ _ _ _ _, False
  |}.

  Definition getter : positional world nat nat := λ f xs w r t,
    f = 4 ∧ xs = [14;2;1] ∧ stage w = Attached ∧
    r = Returned 14 ∧ t = advance Detached w.
  Definition attributes := descriptor_runtime routes 7 15 getter.
  Definition read := generic_get attributes.

  Lemma before log :
    effect_at (read 2 6) (Snapshot Attached log) (Returned 14) (Snapshot Detached log).
  Proof.
    intros r t. rewrite /read /attributes -descriptor_action.
    change ((4 = 4 ∧ [14;2;1] = [14;2;1] ∧ Attached = Attached ∧
      r = Returned 14 ∧ t = Snapshot Detached log) <->
      r = Returned 14 ∧ t = Snapshot Detached log).
    naive_solver.
  Qed.

  Lemma later w :
    stage w ≠ Attached ->
    effect_at (read 2 6) w (Returned (field (stage w))) w.
  Proof.
    destruct w as [[] log]; intros H r t; first done.
    all: by rewrite /read /attributes -descriptor_action.
  Qed.

  (* The profile predicts which release is the last one. Its graph
     proof checks this prediction against the complete root ledger. *)
  Definition stage_after (pinned : bool) := if pinned then Detached else Released.
  Definition discard (pinned : bool) x w :=
    match stage w,x with
    | Detached,14 => advance (stage_after pinned) w
    | _,_ => w
    end.

  Definition model pinned : lookup_model world nat nat := {|
    get := λ kind, match kind with Attribute => read | Item => λ _ _ _ _ _, False end;
    direct_lookup := λ _ _ _, None;
    is_missing := λ kind e, match kind with Attribute => Nat.eqb e 15 | Item => false end;
    clear_missing := λ _ w t, t = w;
    discard_value := λ x w t, t = discard pinned x w;
    report := λ _ _ _, False
  |}.

  Theorem checked_field pinned log :
    effect_at (BuiltinPresence.checked (model pinned) 2 6)
      (Snapshot Attached log) (Returned true) (Snapshot (stage_after pinned) log).
  Proof.
    apply (BuiltinPresence.checked_at _ _ _ _ (Returned (Some 14)) (Snapshot Detached log)).
    - eapply optional_slot_found; [done|apply before].
    - by intros.
  Qed.

  Lemma checked_missing pinned w :
    effect_at (BuiltinPresence.checked (model pinned) 2 12) w (Returned false) w.
  Proof.
    apply (BuiltinPresence.checked_at _ _ _ _ (Returned None) w).
    - eapply optional_slot_missing with (e := 15) (mid := w); try done.
      intros r t. change (read 2 12 w r t <-> r = Raised 15 ∧ t = w).
      by rewrite /read /attributes -descriptor_action; destruct w as [[] log].
    - done.
  Qed.

  Lemma checked_invalid pinned w :
    effect_at (BuiltinPresence.checked (model pinned) 2 2) w (Raised 7) w.
  Proof.
    apply (BuiltinPresence.checked_at _ _ _ _ (Raised 7) w).
    - eapply optional_slot_error; try done.
    - done.
  Qed.
End FieldTest.
