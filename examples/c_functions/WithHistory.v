From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager Interop.
From SnakeEyes.Palladium Require Import Expression PrivateExample GetterHeap ManagerHeap
  ManagerStack ManagerMethod ManagerOutcome WithSource WithExamples WithEffects.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  ManagerCallbacks ManagerBounds ManagerHistory WithBindings.

Local Open Scope nat_scope.

(* Sequential composition charges the larger of the two stack
   requirements. If the first action raises, no capacity is
   required for the second, and the same pending object escapes. *)
Section History.
  Context {W A B E : Type}.
  Variable syms : symbols.
  Local Notation V := (W * state)%type.
  Variable first : effect V A E.
  Variable next : A -> effect V B E.

  Definition chain_continuation (r : api_result A E) : effect V B E :=
    match r with
    | Returned a => next a
    | Raised e => λ v out u, out = Raised e ∧ u = v
    end.

  Lemma history_chain w n r mid k out u :
    history syms first w n r mid ->
    (match r with
      | Returned a => history syms (next a) mid k out u
      | Raised e => k = 0 ∧ out = Raised e ∧ u = mid
      end) ->
    history syms (chain first next) w (Nat.max n k) out u.
  Proof.
    intros Hfirst Hnext.
    apply (history_redirect _ _ (then_history first chain_continuation) _ w).
    - intros σ ans t. unfold chain, then_history.
      split; intros (r' & v & H & Htail); exists r',v; split; first done; by destruct r'.
    - apply (history_compose _ _ _ _ _ _ _ _ _ _ Hfirst).
      destruct r as [x|e]; first done.
      destruct Hnext as [-> [-> ->]]. by apply history_local.
  Qed.
End History.

Definition header_answer form w :=
  match form with DirectHeader => Returned 2 | FieldHeader => entry_reply w end.
Definition after_header form w :=
  match form with DirectHeader => w | FieldHeader => Replaced end.
Definition statement_slots c form w :=
  match header_answer form w with
  | Returned _ => manager_slots c (after_header form w)
  | Raised _ => 0
  end.
Definition statement_log c form w log :=
  match header_answer form w with
  | Returned _ => manager_log c (after_header form w) log
  | Raised _ => log
  end.

Section Statement.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation api := (compiled_operand ptr syms c).
  Local Notation action := (compiled_evaluation ptr syms c).

  Lemma header_history form w log :
    history syms (header_action api form 2) (w,log) 0
      (header_answer form w) (after_header form w,log).
  Proof.
    apply history_local. intros σ. destruct form; first by intros.
    exact (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (entry_effect w))).
  Qed.

  Theorem statement_history form w log :
    history syms (action form) (w,log) (statement_slots c form w)
      (timed_outcome c form w) (Replaced,statement_log c form w log).
  Proof.
    apply (history_redirect syms _ (chain (header_action api form 2)
      (with_context (compiled_context ptr syms c) (λ v, call_object api 7 [v]))) _ (w,log)).
    - intros σ r u. apply timed_trace.
    - apply (history_chain _ _ _ _ _ _ _ (statement_slots c form w) _ _
        (header_history form w log)).
      destruct form.
      + exact (manager_history ptr syms c w log).
      + destruct w as [[]|]; first done; exact (manager_history ptr syms c Replaced log).
  Qed.
End Statement.

Lemma statement_capacity c form w : statement_slots c form w ≤ 1.
Proof. unfold statement_slots. destruct (header_answer form w); [apply one_slot|apply Nat.le_0_l]. Qed.
