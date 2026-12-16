From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples.
From SnakeEyes.Iris Require Import Contract Effects Ownership Size Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionEval
  ExpressionMachine ExpressionEffects ExpressionTyping ExpressionFrame ExpressionEntry
  ExpressionBody ExpressionDispatch.

Local Open Scope string_scope.

(* def echo(x): return x *)
Definition identity_body {Id} (code : Id) :=
  Body code ["x"] (Pools [] []) (Expr.Return (Expr.Local "x")).

Example lower_identity {Id} (code x : Id) :
  lower_frame (identity_body code) [x] = Some [ReadLocal 0].
Proof. reflexivity. Qed.

Example identity_wrong_arity {Id} (code x : Id) :
  lower_frame (identity_body code) [] = None ∧
  lower_frame (identity_body code) [x;x] = None.
Proof. by split. Qed.

Example duplicate_formal_rejected {Id} (code x : Id) :
  lower_frame (Body code ["x";"x"] (Pools [] []) (Expr.Return (Expr.Local "x"))) [x;x] = None.
Proof. reflexivity. Qed.

Lemma identity_execution {W Id} (api : expression_runtime W Id) code x w out after :
  frame_execution (identity_body code) api [x] w out after <-> succeed x w out after.
Proof.
  rewrite (frame_execution_source _ _ _ _ _ _ _ (lower_identity code x)).
  cbn [evaluate_return evaluate identity_body body_statement body_locals formals
    body_inputs option_effect]. simpl.
  destruct out; simpl; unfold succeed; naive_solver.
Qed.

Section Implement.
  Context {W Frame Native : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id), !invGS Σ}.
  Variable api : expression_runtime W Id.
  Variable code : Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable m : call_semantics W Id Id Frame Native.
  Variable key : Frame.
  Local Notation target := (PythonFrame (Native := Native) key).
  Local Notation hold := (root γ).
  Local Notation runtime δ := (physical δ (graph_runtime heap γ id extra)).
  Local Notation implementation δ := (frame_entry api (identity_body code) δ).

  Hypothesis echoes : unary_entry m target succeed.
  Hypothesis available : ∀ f x w, resolve m f [x] w = target -> live (heap w) code.

  Lemma identity_frame_spec δ :
    ⊢ body_spec m (runtime δ) hold target (implementation δ).
  Proof.
    apply frame_body_spec. intros f xs w Hsel.
    destruct (echoes _ _ _ Hsel) as (x & -> & Haction).
    exists [ReadLocal 0]. split; first apply lower_identity.
    split; first by constructor; [eapply available|constructor].
    eapply type_local with (v := ObjectValue x); first done. constructor.
    exists (Returned x). split; first done. by apply Haction.
  Qed.

  (* The returned object can alias the input or even the callable.
     The caller still owns three occurrences in the postcondition. *)
  Theorem run_identity_frame δ f x w :
    resolve m f [x] w = target ->
    hold f -∗ hold x -∗ runtime δ w None -∗
    run (implementation δ) (f,[x]) (λ out,
      ⌜out = Returned x⌝ ∗ hold f ∗ hold x ∗ hold x ∗ runtime δ w None)%I.
  Proof.
    iIntros (Hsel) "Hf Hx Hw".
    iPoseProof (identity_frame_spec δ) as "#Hspec".
    iPoseProof ("Hspec" $! f [x] w with "[//] Hf [Hx] Hw") as "H".
    { rewrite /positional_refs big_sepL_singleton. done. }
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "((Hf & Hx & Hout) & Hw)".
    destruct (echoes _ _ _ Hsel) as (y & [= <-] & Haction).
    apply Haction in Hrun as [-> ->].
    iEval (rewrite /positional_refs big_sepL_singleton) in "Hx". by iFrame.
  Qed.
End Implement.

(* A registry can now select either an evaluated Python body or
   the pre-existing native echo. Wrong arity takes OtherEntry. *)
Section Registry.
  Context {W Id Frame : Type}.
  Variable api : expression_runtime W Id.
  Variable identify : Id -> W -> destination Frame callback.
  Variable code : Frame -> Id.
  Variable fallback : positional W Id Id.
  Local Notation bodies := (λ key, identity_body (code key)).
  Local Notation execute := (λ key, frame_or_fallback api (bodies key) fallback).
  Local Notation base := (registry identify execute fallback).

  Definition echo_registry := checked_frames base bodies.

  Lemma python_echo_target key f x w :
    identify f w = PythonFrame key ->
    resolve echo_registry f [x] w = PythonFrame key.
  Proof.
    intros H. apply checked_frame. rewrite select_one.
    split; first done. eexists. by apply lower_identity.
  Qed.

  Lemma python_echo key : unary_entry echo_registry (PythonFrame key) succeed.
  Proof.
    intros f xs w Hsel. apply checked_frame in Hsel as [_ [ops Hlower]].
    have Hlen : length xs = 1 := proj1 (proj2 (lower_frame_valid _ _ _ Hlower)).
    destruct xs as [|x [|y ys]]; try done. exists x. split; first done.
    intros out after. apply (identity_execution api (code key)).
  Qed.

  Lemma native_echo : unary_entry echo_registry (NativeEntry Echo) succeed.
  Proof. apply native_preserved, registered_echo. Qed.

  Theorem echo_substitution key f native x w out after :
    identify f w = PythonFrame key -> identify native w = NativeEntry Echo ->
    (call echo_registry f [x] w out after <-> call echo_registry native [x] w out after).
  Proof.
    intros Hf Hn. rewrite (call_unary _ _ _ _ _ _ _ _ (python_echo key)
      (python_echo_target _ _ _ _ Hf)).
    symmetry. apply (call_unary _ _ _ _ _ _ _ _ native_echo).
    by apply checked_native; rewrite select_one.
  Qed.
End Registry.
