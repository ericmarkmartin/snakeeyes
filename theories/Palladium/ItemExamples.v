From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Typing Safety Sequences Length
  Items Retention Tactics Examples.

Definition after_use γ η : postcondition exampleΣ (sequence_state nat) nat :=
  λ w out, (⌜out = Returned 0%Z⌝ ∗
    evidence (inspected_locals γ η 4 3 receiver_header (Some StoredLength)) w)%I.

Definition detached_exit out σ :=
  out = Returned 0%Z ∧ exit_valid objects out σ ∧
  payloads (storage σ.1) !! 3 = Some (receiver_header,Published ListPayload []) ∧
  inspected σ.1 4.

(* Both entries originally point at 4. Clearing removes both container
   references. The program still owns the item in local 0. *)
Example inspect_detached_item :
  state_safe ListPayload (read_clear_use 0 (ReturnConstant 0)) detached_exit.
Proof.
  eapply derive_state_safety with (Q := after_use).
  - intros γ η δ. eapply retain_after_clear with (y := 4); first done.
    palladium_step. iIntros (w) "Henv". by iFrame.
  - iIntros (γ η after out) "Hr [%Heq Henv]". subst out.
    iDestruct (graph_exit objects exampleΣ γ (sequence_extra 5 γ η) after (Returned 0%Z)
      with "Hr") as %Hexit.
    iEval (rewrite /evidence /inspected_locals /initial big_sepL_cons big_sepL_singleton /=)
      in "Henv".
    iDestruct "Henv" as "[%Hitem [Hpub _]]".
    iDestruct (observe_sequence with "Hr Hpub") as %[_ Hrow]. done.
Qed.

(* The miss exits before the unreachable continuation. It creates
   neither a local nor a scalar register. *)
Definition missed_index family out σ :=
  out = Raised 5 ∧ exit_valid objects out σ ∧
  payloads (storage σ.1) !! 3 = Some (receiver_header,Published family receiver_items).

Lemma item_miss family n next :
  at_index receiver_items n = None ->
  state_safe family (BindItem 0 n next) (missed_index family).
Proof.
  intros Hmiss.
  eapply derive_state_safety with (Q := λ γ η after out,
    (⌜out = Raised 5⌝ ∗ evidence
      (initial γ η 3 receiver_header family receiver_items (Some StoredLength)) after)%I).
  - intros γ η δ. eapply bind_item.
    + iIntros (_ w) "Henv". by iFrame.
    + intros y Hy. congruence.
  - iIntros (γ η after out) "Hr [%Heq Henv]". subst out.
    iDestruct (graph_exit objects exampleΣ γ (sequence_extra 5 γ η) after (Raised 5)
      with "Hr") as %Hexit.
    iEval (rewrite /evidence /initial big_sepL_singleton /=) in "Henv".
    iDestruct "Henv" as "[Hpub _]".
    iEval (rewrite state_store) in "Hr". iDestruct "Hr" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow. done.
Qed.

Example miss_skips_unbound_register :
  state_safe TuplePayload (BindItem 0 2 (ReturnScalar 0)) (missed_index TuplePayload).
Proof. by apply item_miss. Qed.

Example raw_negative_index_misses :
  state_safe ListPayload (BindItem 0 (-1) (ReturnConstant 0)) (missed_index ListPayload).
Proof. by apply item_miss. Qed.
