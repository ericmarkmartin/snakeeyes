From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership Tracing TracingUpdates MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionGraph SavedGlobalModel GetterHeap
  PresenceGraph PresenceLookup PresenceProgram.

Import Watched FieldTest WatchCall.
Definition test_stack which :=
  [ObjectValue 6; ObjectValue 2; ObjectValue (function which); ObjectValue 22].
Definition test_roots which pinned :=
  active_roots table (body_inputs (args which pinned)) (test_stack which).

(* At the point of invocation, the complete ledger consists of the
   reserved objects, the saved operands, code literals and arguments.
   The third local determines whether there is a second root for 14. *)
Lemma test_alias which pinned :
  14 ∈ reserve ⊎ list_to_set_disj (test_roots which pinned) <-> pinned = true.
Proof.
  rewrite /reserve gmultiset_elem_of_disj_union !elem_of_list_to_set_disj.
  change (14 ∈ globals ∨ 14 ∈ [6;2;function which;22;6;function which;2;keep pinned;22;8] <-> pinned = true).
  destruct which,pinned; rewrite /globals /function /keep; set_solver.
Qed.

Section Lifetime.
  Context `{!objectsG Σ nat}.
  Definition retirement (γ : object_names) w (_ : option nat) : iProp Σ :=
    match stage w with Released => retired γ 14 | _ => emp end.
  Variable γ : object_names.
  Local Notation store := (tracing_state γ).
  Local Notation frame := (tracing_policy heap reserve retirement γ).
  Local Notation support := (supports_expression γ heap frame).
  Local Notation obs := (lift_value ObjectValue).

  (* Root the getter result while it is still installed. The class
     write then detaches it without invalidating any argument loan. *)
  Lemma field_detach rs :
    store starting rs ==∗ store detached (rs ⊎ {[+ 14 +]}) ∗ root γ 14.
  Proof.
    iIntros "Hs".
    have Hobj : live starting 14 by exists active_descriptor.
    have Howner : object_at starting 1 (owner_record (Installed false)) by done.
    have Hnew : live starting 11 by exists (global_plain []).
    iMod (traced_root _ _ _ _ Hobj with "Hs") as "[Hs $]".
    by iApply (traced_put_attribute _ _ _ _ _ read_key _ Howner Hnew with "Hs").
  Qed.

  (* A sole root authorizes the callback and individual retirement.
     A second occurrence protects the descriptor. We only consume
     the temporary returned by the getter. *)
  Lemma field_discard rs pinned :
    (14 ∈ rs <-> pinned = true) ->
    let after := Snapshot (stage_after pinned) [] in
    store detached (rs ⊎ {[+ 14 +]}) -∗ root γ 14 ==∗
      store (heap after) rs ∗ retirement γ after None.
  Proof.
    intros Halias after. iIntros "Hs Hr".
    destruct pinned.
    - iMod (traced_drop with "Hs Hr") as "$". done.
    - have Hx : object_at detached 2 shadow_record by done.
      have Hv : live detached 11 by exists (global_plain []).
      have Hobj : object_at changed 14 active_descriptor by done.
      have Hlast : 14 ∉ rs by rewrite Halias.
      iMod (traced_put_attribute _ _ _ _ _ read_key _ Hx Hv with "Hs") as "Hs".
      iApply (traced_last _ _ _ _ _ Hobj Hlast (closed after) with "Hs Hr").
  Qed.

  Lemma test_support which pinned :
    ⊢ support (test_roots which pinned) initial
      (obs (invoke pinned (function which) [2;6])).
  Proof.
    iApply (supports_traced _ _ _ _ _ _ _ _ _ (answer which)
      (lift_value_at ObjectValue _ _ _ _ (test_at which pinned))); first done.
    iIntros "Hs _". iMod (field_detach with "Hs") as "[Hs Hr]".
    destruct which.
    - iModIntro. by iFrame.
    - iMod (field_discard _ _ (test_alias CheckPresence pinned) with "Hs Hr")
        as "[Hs $]".
      iApply (traced_root with "Hs"). apply (booleans _ true).
  Qed.
End Lifetime.
