From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectProgram ArrayDrain ArrayProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership OperatorPhase
  GraphTransition Realization RootExchange BoundedLoop ArrayDrain.
From SnakeEyes.Runtime Require Import Indexed Length ArrayResize HintExample ArrayDrainExample.
From SnakeEyes.Iris Require Import ArrayProgram PoolCall HintExample.

Local Notation state_t := ArrayDrainExample.world.
Definition admitted limit (_ : obj) (_ : unit) (_ : length_value maximum) (w : state_t) :=
  (length (input w) < limit)%nat.
Definition rank (_ : obj * unit * cursor obj) (w : state_t) := length (input w).

Section Bound.
  Context {A : Type}.
  Variable kind : array_kind.
  Variable f : failure.
  Variable dst : obj.
  Variable deliver_to : cursor obj -> obj.
  Variable reply : cursor obj -> A.
  Local Notation service := (allocator kind f dst deliver_to reply).
  Local Notation p := (ArrayResize.worker (maximum:=maximum) kind service (read f)).
  Local Notation m := (ArrayProgram.model p).

  Lemma decreasing limit : advancing m (admitted limit) (decreases rank).
  Proof.
    intros it token c w d mid _ Hstep.
    exact (progress kind f dst deliver_to reply it token c w d mid Hstep).
  Qed.

  Lemma bounded limit : below m (admitted limit) rank limit.
  Proof.
    intros it token n w c mid Hvalid Hseed.
    rewrite /rank (initial_input kind f dst deliver_to reply n w c mid Hseed). done.
  Qed.
End Bound.

Section Runs.
  Context `{!objectsG Σ obj, !ghost_varG Σ (state_t * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation state := (GraphTransition.state (W:=state_t) γ pool η).
  Local Notation runtime := (account γ pool η kept).
  Local Notation slots xs := (roots γ xs).

  Lemma tuple_run f n xs r last :
    packed f n xs = Some (r,last) ->
    hold Iterator -∗ state (start xs) None ==∗
      hold Iterator ∗ success_refs hold r ∗ state last (pending r) ∗ slots (kept last).
  Proof.
    intros Hrun. set k := S (length xs).
    have Hbound : admitted k Iterator tt n (start xs) by apply Nat.lt_succ_diag_r.
    iIntros "Hit Hw".
    iMod (ArrayProgram.execute γ pool η kept (tuple_program f) (private TuplePayload)
      (λ x, [x]) (admitted k) emp%I (Raised Overflow) rank k
      (decreasing TuplePayload f Target target target k)
      (bounded TuplePayload f Target target target k)
      Iterator tt n (start xs) k r last pool_live Hbound Hrun with "[] Hit [Hw]") as "H".
    - done.
    - iFrame. rewrite /kept /= RootExchange.none. done.
    - iDestruct "H" as "(_ & Hit & Hr & Hw & Hslots)". iFrame. iModIntro.
      destruct r; last done. by rewrite /success_refs RootExchange.one.
  Qed.

  Lemma list_run f n xs r last :
    listed f n xs = Some (r,last) ->
    hold Target -∗ hold Iterator -∗ state (start xs) None ==∗
      hold Target ∗ hold Iterator ∗ state last (pending r) ∗ slots (kept last).
  Proof.
    intros Hrun. set k := S (length xs).
    have Hbound : admitted k Iterator tt n (start xs) by apply Nat.lt_succ_diag_r.
    iIntros "Hdst Hit Hw".
    iMod (ArrayProgram.execute γ pool η kept (list_program f Target) (private ListPayload)
      (λ _, []) (admitted k) (hold Target) (Raised Overflow) rank k
      (decreasing ListPayload f Target (λ _, Target) (λ _, tt) k)
      (bounded ListPayload f Target (λ _, Target) (λ _, tt) k)
      Iterator tt n (start xs) k r last pool_live Hbound Hrun with "Hdst Hit [Hw]") as "H".
    - iFrame. rewrite /kept /= RootExchange.none. done.
    - iDestruct "H" as "($ & $ & _ & $ & $)". done.
  Qed.

  (* In addition to the caller's iterator and the returned tuple, the
     initialized prefix holds two item references and one iterator. *)
  Lemma aliases :
    hold Iterator -∗ state (start sample) None ==∗
      hold Iterator ∗ hold Value ∗ state packed_result None ∗
      hold Item ∗ hold Item ∗ hold Iterator.
  Proof.
    iIntros "Hit Hw".
    iMod (tuple_run Available zero sample (Returned Value) packed_result
      (proj1 ArrayDrainExample.aliases) with "Hit Hw") as "($ & $ & $ & H)".
    change (kept packed_result) with [Item;Item;Iterator].
    by rewrite RootExchange.more RootExchange.more RootExchange.one.
  Qed.

  Lemma refused_growth :
    hold Iterator -∗ state (start pair_input) None ==∗
      hold Iterator ∗ state refused (Some Overflow).
  Proof.
    iIntros "Hit Hw".
    iMod (tuple_run (Refuse Grow) ArrayDrainExample.one pair_input (Raised Overflow)
      refused (proj1 growing) with "Hit Hw") as "($ & _ & $ & _)". done.
  Qed.

  Lemma consumed_growth :
    hold Iterator -∗ state (start pair_input) None ==∗
      hold Iterator ∗ state retired (Some Overflow) ∗ hold Item.
  Proof.
    iIntros "Hit Hw".
    iMod (tuple_run (Retire Grow) ArrayDrainExample.one pair_input (Raised Overflow)
      retired (proj1 (proj2 growing)) with "Hit Hw") as "($ & _ & $ & H)".
    change (kept retired) with [Item]. by rewrite RootExchange.one.
  Qed.

  Lemma list_failure :
    hold Target -∗ hold Iterator -∗ state (start [Item]) None ==∗
      hold Target ∗ hold Iterator ∗ state deferred (Some Overflow) ∗ hold Item.
  Proof.
    iIntros "Hdst Hit Hw".
    iMod (list_run (Refuse Trim) eight [Item] (Raised Overflow) deferred
      (proj2 shrinking) with "Hdst Hit Hw") as "($ & $ & $ & H)".
    change (kept deferred) with [Item]. by rewrite RootExchange.one.
  Qed.
End Runs.
