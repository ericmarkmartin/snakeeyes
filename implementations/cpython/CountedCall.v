From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution SequentialWP StackWP CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeWP NativeClosedWP
  NativeStackStorage.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy.

Local Open Scope nat_scope.

Section Retain.
  Context {W Frame A B : Type}.
  Variable choose : nat -> list nat -> W * state -> destination Frame callback.
  Variable python : participant (W * state) nat nat Frame A B.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable imports : addr -> list val -> W -> option nat -> service nat -> W -> Prop.
  Variable fallback : positional (W * state) nat nat.
  Local Notation native := (native_with_fallback ptr (method_entry ptr syms) imports fallback).
  Local Notation p := (mixed choose python native).
  Context `{!invGS Σ, !objectsG Σ nat, !ghost_varG Σ (machine_state (W * state) nat)}.
  Variable δ : gname.
  Variable γ : object_names.
  Variable graph : object_heap nat.
  Variable roots : gmultiset nat.
  Variable outside : object_heap nat -> nat -> nat.
  Variable x : nat.
  Variable n : Z.
  Local Notation object := (address_of ptr x).
  Local Notation entry := (stack_call p δ).
  Local Notation token := (machine_token (W:=W*state) (Id:=nat) δ).
  Local Notation refs rs := (external_count outside graph x + multiplicity x rs).
  Local Notation retained := (roots ⊎ {[+ x +]}).

  Definition after_retain (w : W) (φ : val -> state -> Prop)
      (r : api_result nat nat) (after : W * state) :=
    (⌜r = Returned x ∧ after.1 = w ∧ φ (val_of_loc object) after.2 ∧
       count_matches (refs retained) (incremented n)⌝ ∗
     object_store γ graph retained ∗ root γ x ∗ root γ x)%I.

  (* A completed closed C execution supplies the returned pointer and
     an observation of the changed heap. Only then issue the new root.
     The observation can also record the pending C callers' releases. *)
  Theorem wp_counted_exit f w σ φ tail :
    choose f [x] (w,σ) = NativeEntry Echo ->
    adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc object)) σ φ ->
    (∀ v τ, φ v τ -> ∃ υ, counted_result object n tail v υ) ->
    count_matches (refs roots) n ->
    token ((w,σ),None) -∗ object_store γ graph roots -∗ root γ x -∗
    run entry (f,[x]) (frame_reply δ (after_retain w φ)).
  Proof.
    iIntros (Hsel Hsafe Hret Hmatch) "Ht Hs Hx". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ (w,σ) with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    iApply (wp_closed_native choose python ptr (method_entry ptr syms)
      imports fallback δ _ _ _ _ _ _ _ Hsafe with "Ht").
    iIntros (v τ Hresult) "Ht".
    destruct (Hret _ _ Hresult) as (υ & -> & _).
    iApply (wp_exit choose python ptr (method_entry ptr syms)
      imports fallback δ (Returned x) with "Ht").
    iIntros "Ht". iApply (sequential_update (stack_sequence p) δ).
    iMod (root_duplicate with "Hs Hx") as "(Hs & Hx & Hnew)".
    iModIntro. iApply "Hk". iExists (w,τ). iFrame "Ht".
    rewrite /after_retain. iFrame "Hs Hx Hnew". iPureIntro.
    split; first done. split; first done. split; first done.
    rewrite multiplicity_disj_union multiplicity_singleton_eq Nat.add_1_r Nat.add_succ_r.
    by apply count_increment.
  Qed.

  Theorem wp_closed_retain f w σ φ slots tail :
    choose f [x] (w,σ) = NativeEntry Echo ->
    adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc object)) σ φ ->
    (∀ v τ, φ v τ -> unwinds slots (counted_result object n tail) v τ) ->
    count_matches (refs roots) n ->
    token ((w,σ),None) -∗ object_store γ graph roots -∗ root γ x -∗
    run entry (f,[x]) (frame_reply δ (after_retain w φ)).
  Proof.
    intros Hsel Hsafe Hpop. apply (wp_counted_exit _ _ _ _ tail Hsel Hsafe).
    intros v τ Hφ. destruct (Hpop v τ Hφ) as (hs & _ & Hresult). by eexists.
  Qed.
End Retain.
