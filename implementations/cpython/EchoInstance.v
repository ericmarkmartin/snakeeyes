From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result HookOverride NativeExamples CallStack.
From SnakeEyes.Iris Require Import HookOverride.
From SnakeEyes.Palladium Require Import ExpressionHookOwnership StackWP.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeAdequacy.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms.
From SnakeEyes.CPython Require Import ReferenceCode Increment ReferenceCounts EchoAdequacy
  MixedEchoSafety.

Local Open Scope Z_scope.

(* The caller and function addresses agree with the earlier mixed
   program. Install Py_IncRef and its two helpers in the C table. *)
Definition echo_table : gmap addr function :=
  <[96 := impl_Py_IncRef (fn_loc 128)]>
    (<[128 := impl_Py_XINCREF (fn_loc 144)]>
      (<[144 := impl_Py_INCREF]> (st_fntbl initial_c))).

Definition header_tail := (i2v 0 u32 ++ val_of_loc (handle 1))%list.

Definition header_state n tail : state :=
  let bytes := ref_data n tail in
  {| st_heap := {|
       hs_heap := heap_alloc 1200 bytes 14 ∅;
       hs_allocs := <[14 := Allocation 1200 (length bytes) true HeapAlloc]> ∅
     |};
     st_fntbl := echo_table |}.

Definition echo_start_state n := header_state n header_tail.

Lemma echo_installed n : echo_link symbols_here 128 144 (echo_start_state n).
Proof.
  unfold echo_link. cbn [symbols_here echo_start_state header_state st_fntbl echo_at increment_at].
  unfold echo_table. by simplify_map_eq.
Qed.

Lemma echo_storage n :
  alloc_new_blocks vacant_heap HeapAlloc [handle 11] [ref_data n header_tail]
    (st_heap (echo_start_state n)).
Proof.
  eapply AllocNewBlock_cons; last constructor.
  refine (AllocNewBlock vacant_heap (handle 11) 14 HeapAlloc (ref_data n header_tail) _ _ _ _).
  - done.
  - apply lookup_empty.
  - rewrite /ref_data length_app i2v_length. by vm_compute.
  - intros a _. apply lookup_empty.
Qed.

Lemma header_aligned : has_layout_loc (handle 11) (it_layout u32).
Proof. unfold has_layout_loc, aligned_to. case_match; last done. by exists 300. Qed.

Lemma echo_example_safe n :
  0 < n -> n ∈ u32 ->
  adequate (Λ:=c_lang) NotStuck (invoke_c 64 (pair_values NULL_loc (handle 11)))
    (echo_start_state n) (counted_result (handle 11) n header_tail).
Proof.
  intros Hpos Hn. apply (echo_adequate _ _ _ _ _ _ _ _ (echo_installed n) (echo_storage n)
    Hpos Hn); [done|apply header_aligned|done].
Qed.

Local Open Scope nat_scope.

Definition example_program := mixed_program handles symbols_here plain_hooks.
Definition counted_call n extra :=
  adequate (Λ:=stack_language example_program) NotStuck (Dispatching 13 [15;11] [])
    (((hook_start,[]),echo_start_state n),None)
    (echo_observation handles 11 n header_tail (λ _ _, 0) hook_start [] extra).

Lemma echo_example n extra :
  Forall (live (field_heap hook_start)) extra ->
  count_matches (external_count (λ _ _, 0) (field_heap hook_start) 11 +
    multiplicity 11 (echo_roots 11 extra)) n ->
  counted_call n extra.
Proof.
  intros Hlive Hmatch.
  apply (counted_echo_safe handles symbols_here plain_hooks 11 n header_tail (λ _ _, 0)).
  - apply echo_example_safe; [by apply Hmatch|].
    destruct Hmatch as [[Hlo Hhi] _]. split; last done. change (0 ≤ n)%Z. lia.
  - apply hook_closed.
  - do 4 (constructor; first by exists hook_object).
    done.
  - done.
Qed.

Example echo_ordinary : counted_call 1 [].
Proof. apply echo_example; first done. vm_compute. intuition congruence. Qed.

Example echo_aliased : counted_call 2 [11].
Proof.
  apply echo_example; first by constructor; [exists hook_object|].
  vm_compute. intuition congruence.
Qed.

Example echo_saturated : counted_call (max_int u32) [].
Proof. apply echo_example; first done. apply saturation_sticky. Qed.
