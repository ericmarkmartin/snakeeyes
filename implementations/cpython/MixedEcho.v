From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup HookOverride
  Interop NativeExamples CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  StackRuns StackProgram StackCallbacks ExpressionHook ExpressionHookOwnership FrameControl CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeAdequacy
  NativeClosed NativeClosedWP NativeWP.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy.

Local Open Scope nat_scope.

Section Physical.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable model : lookup_model hook_world nat unit.
  Local Notation python := (frame_participant (callback_interface model) callback_bodies).
  Local Notation p := (mixed_program ptr syms model).
  Local Notation m := (stack_semantics p).
  Local Notation address x := (address_of ptr x).
  Local Notation body x := (invoke_c (echo_at syms) (pair_values NULL_loc (address x))).
  Local Notation returned x := (val_of_loc (address x)).
  Variable x : nat.
  Variable n : Z.
  Variable tail : val.
  Variable σ : state.
  Hypothesis Hsafe : adequate (Λ:=c_lang) NotStuck (body x) σ (counted_result (address x) n tail).

  (* The old program has an increment import, but its address is now
     defined. All of this invocation's steps are ordinary C steps. *)
  Theorem mixed_count_path w log out u next τ :
    stack_terminates p (Dispatching 13 [15;x] []) (((w,log),σ),None) out ((u,next),τ) <->
    stack_terminates (callback_program model) (Dispatching 13 [15;x] []) (w,None) out u ∧
      next = log ∧ native_path (body x) σ (returned x) τ ∧ counted_result (address x) n tail (returned x) τ.
  Proof.
    rewrite !call_termination (stack_echo_call model x w out u).
    transitivity (call m 15 [x] ((w,log),σ) out ((u,next),τ)).
    { exact (mixed_caller ptr syms model 13 15 x _ _ _). }
    change (call m 15 [x] ((w,log),σ) out ((u,next),τ)) with
      (body_run p (inr (Running (body x))) (((w,log),σ),None) out ((u,next),τ)).
    split.
    - intros H. destruct (closed_run choose_entry python ptr (method_entry ptr syms)
        (method_import ptr syms record_retain) (reject_call 7)
        _ _ _ _ _ _ _ Hsafe H) as (υ & [= -> -> ->] & Herr & Hpath & Hresult).
      have Hout : out = Returned x.
      { apply (exit_value_inj ptr); first done. exact (proj1 Hresult). }
      subst out. split; first done. split; first done. by split.
    - intros [[-> ->] [-> [Hpath _]]].
      exact (path_run choose_entry python ptr (method_entry ptr syms)
        (method_import ptr syms record_retain) (reject_call 7) (body x) σ (w,log) (Returned x) τ Hpath).
  Qed.

  Context `{!invGS Σ, !objectsG Σ nat, !ghost_varG Σ (machine_state (observed * state) nat)}.
  Variable δ : gname.
  Variable γ : object_names.
  Variable roots : gmultiset nat.
  Variable outside : object_heap nat -> nat -> nat.
  Local Notation entry := (stack_call p δ).
  Local Notation token := (machine_token (W:=observed*state) (Id:=nat) δ).
  Local Notation refs w rs := (external_count outside (field_heap w) x + multiplicity x rs).
  Local Notation retained := (roots ⊎ {[+ x +]}).

  Definition after_count w log (out : api_result nat nat) (after : observed * state) :=
    (⌜out = Returned x ∧ after.1 = (w,log) ∧
       counted_result (address x) n tail (returned x) after.2 ∧
       count_matches (refs w retained) (incremented n)⌝ ∗
      object_store γ (field_heap w) retained ∗ root γ x ∗ root γ x)%I.

  Lemma wp_counted_native w log :
    count_matches (refs w roots) n ->
    token (((w,log),σ),None) -∗ object_store γ (field_heap w) roots -∗ root γ x -∗
    run entry (15,[x]) (frame_reply δ (after_count w log)).
  Proof.
    iIntros (Hmatch) "Ht Hs Hx". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ ((w,log),σ) with "Ht"). iIntros "Ht".
    iApply (wp_closed_native choose_entry python ptr (method_entry ptr syms)
      (method_import ptr syms record_retain) (reject_call 7) δ _ _ _ _ _ _ _ Hsafe with "Ht").
    iIntros (v τ Hresult) "Ht". rewrite (proj1 Hresult).
    iApply (wp_exit choose_entry python ptr (method_entry ptr syms)
      (method_import ptr syms record_retain) (reject_call 7) δ (Returned x) with "Ht").
    iIntros "Ht". iApply (sequential_update (stack_sequence p) δ).
    iMod (root_duplicate with "Hs Hx") as "(Hs & Hx & Hnew)".
    iModIntro. iApply "Hk". iExists ((w,log),τ). iFrame "Ht".
    rewrite /after_count. iFrame "Hs Hx Hnew". iPureIntro.
    split; first done. split; first done. split.
    - by rewrite -(proj1 Hresult).
    - rewrite multiplicity_disj_union multiplicity_singleton_eq Nat.add_1_r Nat.add_succ_r.
      by apply count_increment.
  Qed.

  (* The caller is the same lowered Python expression used with the
     import-only table. Its returned and borrowed roots are independent. *)
  Theorem wp_counted_caller w log :
    count_matches (refs w roots) n ->
    token (((w,log),σ),None) -∗ object_store γ (field_heap w) roots -∗ root γ x -∗
    run entry (13,[15;x]) (frame_reply δ (after_count w log)).
  Proof.
    iIntros (Hmatch) "Ht Hs Hx".
    iApply (wp_forward_caller choose_entry (callback_interface model) callback_bodies
      (c_callbacks ptr syms) δ 13 15 x CallerFrame 14 ((w,log),σ) _ eq_refl eq_refl with "Ht").
    iIntros "Ht". by iApply (wp_counted_native with "Ht Hs Hx").
  Qed.
End Physical.
