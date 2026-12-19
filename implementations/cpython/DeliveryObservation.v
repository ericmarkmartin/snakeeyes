From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Lookup HookOverride RetainedHook
  CallStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList GraphBootstrap HookOverride.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP TokenAdequacy
  ExpressionEffects ExpressionTransition ExpressionGraph ExpressionHook ExpressionHookOwnership
  StackWP StackRuns StackCallbackGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeFraming NativeUnchanged NativeFields NativeReclaim NativeInitialize.
From SnakeEyes.Examples.CFunctions Require Import MixedCallbacks MixedSafety.
From SnakeEyes.CPython Require Import VectorImage VectorProbeInstance ProbeRelay ProbeProgram
  ProbeOwnership PendingFields ProbeStorage DeliveryHeap DeliveryTable DeliveryProgram
  ReaderDeliveryWP.

Local Open Scope Z_scope.

Lemma disjoint_image (base h : heap_state) (l : loc) (old value : val) :
  base.(hs_heap) ⊆ h.(hs_heap) -> length value = length old ->
  (∀ p c, base.(hs_heap) !! p = Some c -> p < l.2 ∨ l.2 + length old ≤ p) ->
  base.(hs_heap) ⊆ (local_update h l old value).(hs_heap).
Proof.
  intros Hbase Hlen Hout. rewrite map_subseteq_spec. intros p c Hp.
  have Ho := Hout p c Hp.
  have Hn : p < l.2 ∨ l.2 + length value ≤ p by lia.
  cbn [local_update hs_heap]. unfold heap_upd.
  rewrite (heap_update_lookup_not_in_range _ _ _ _ _ _ Hn)
    (heap_update_lookup_not_in_range _ _ _ _ _ _ Ho).
  exact (lookup_weaken _ _ _ _ Hp Hbase).
Qed.

Lemma reply_includes_probe s r t :
  reader_case r -> extends_heap (reply_image s r) t -> extends_heap (probe_heap s) t.
Proof.
  destruct (delivery_image s) as (Horig & Hids & _).
  intros Hcase (Hm & Ha & Hv). split; last split; last exact Hv.
  - destruct Hcase as [->| ->].
    { trans (delivery_heap s).(hs_heap); [exact Horig|exact Hm]. }
    trans (delivered_heap s).(hs_heap); last exact Hm.
    apply (disjoint_image _ _ delivery_cell (val_of_loc NULL_loc) delivery_value Horig eq_refl). intros p c Hp.
    right. change (624 + 8 ≤ p). destruct (decide (1024 ≤ p)); first lia.
    unfold probe_heap, probe_base in Hp. cbn [hs_heap] in Hp. unfold heap_alloc in Hp.
    rewrite heap_update_lookup_not_in_range in Hp; last lia.
    rewrite heap_update_lookup_not_in_range in Hp; [by rewrite lookup_empty in Hp|lia].
  - trans (delivery_heap s).(hs_allocs); first exact Hids.
    by destruct Hcase as [->| ->].
Qed.

Lemma reply_pending s r t :
  reader_case r -> extends_heap (reply_image s r) t ->
  pending_fields probe_pointers probe_sites (pending r) t.
Proof.
  intros Hcase Hgrow. eapply (pending_kept _ _ _ _ _ (λ l n, growing_bounds _ _ l n Hgrow)).
  { destruct Hgrow as [Hm [Ha _]]. by apply fields_grow. }
  destruct Hcase as [->| ->]; last apply delivered_pending.
  have Hg := delivery_grows s.
  eapply (pending_kept _ _ _ _ _ (λ l n, growing_bounds _ _ l n Hg)).
  { destruct Hg as [Hm [Ha _]]. by apply fields_grow. }
  apply reader_clear.
Qed.

Local Open Scope nat_scope.

Section Agreement.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Variable log : list nat.
  Variable answer : api_result nat unit.
  Variable final : hook_world.
  Local Notation p := (delivery_program s model).
  Local Notation start := (delivery_table s).
  Local Notation top := (Dispatching 13 [10;11] []).
  Local Notation initial := (((hook_start,log),start),None).
  Local Notation out := (name_exception (λ _ : unit,7) answer).

  Definition physical_observation (r : api_result nat nat)
      (u : machine_state (observed * state) nat) :=
    r = out ∧ u.2 = pending r ∧ u.1.1 = (final,log) ∧
    u.1.2.(st_fntbl) = start.(st_fntbl) ∧ extends_heap (reply_image s r) u.1.2.(st_heap) ∧
    pending_fields probe_pointers probe_sites (pending r) u.1.2.(st_heap) ∧
    vector_image u.1.2.(st_heap) probe_object (probe_target s) probe_class
      (probe_flags s) 48 (i2v (probe_flags s) u64) (probe_offset s) ∧
    heap_closed (field_heap final) ∧
    Forall (live (field_heap final)) (exit_identity r :: probe_pins).

  Hypothesis Hcase : reader_case out.

  Theorem physical_reader_safe :
    reader_update (Σ:=mixed_Σ) model answer final ->
    adequate (Λ:=stack_language p) NotStuck top initial physical_observation.
  Proof.
    intros Hreader. apply (token_adequacy (stack_language p) mixed_Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update (stack_sequence p) δ).
    have Hp : rooted (field_heap hook_start) (list_to_set_disj probe_pins).
    { intros x Hx. apply elem_of_list_to_set_disj in Hx.
      exact (proj1 (Forall_forall _ _) pin_liveness x Hx). }
    iMod (bootstrap_graph _ _ (hook_closed _) Hp) as (γ) "(Hs & _ & Hr)".
    iEval (rewrite roots_from_multiset) in "Hr".
    iMod (lend_operands γ with "[$Hs $Hr]") as "Hledger".
    iPoseProof (wp_physical_call s model log answer final Hcase γ δ Hreader with "Ht Hledger") as "Hrun".
    iModIntro. iApply "Hrun". iIntros (r) "H".
    iDestruct "H" as (u) "(Ht & _ & %H & Hledger)".
    destruct H as (Hr & Hu & Htable & Hkeep).
    iDestruct (probe_live with "Hledger") as %Hlive.
    iApply (wp_finish p δ u with "Ht"). iIntros "Ht".
    iExists (u,pending r). iFrame "Ht". iPureIntro.
    split; first done. split; first done. split; first done. split; first done.
    split; first done. subst r. split; first exact (reply_pending s out _ Hcase Hkeep).
    split; last done. exact (vector_image_grows _ _ _ _ _ _ _ _ _
      (reply_includes_probe s out _ Hcase Hkeep) (probe_image s)).
  Qed.
End Agreement.
