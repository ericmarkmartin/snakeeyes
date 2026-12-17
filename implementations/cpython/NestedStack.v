From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  CallerWP ExpressionProduct FrameControl FrameThunk StackProgram NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeStackStorage NativeInitialize.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  NestedExecution RelayWP.
Local Open Scope nat_scope.

(* The Python callers of this program do not inspect the choice of
   native implementation or its stack representation. *)
Definition chain_services :=
  (addr -> list val -> unit * list nat -> option nat -> service nat -> unit * list nat -> Prop)%type.
Definition chain_fallback := positional (unit * list nat * state) nat nat.
Definition chain_default : chain_fallback :=
  keep_c (extended_fallback (Aux:=list nat) (reject_call (W:=unit) 7)).

Definition native_chain_with ptr syms (imports : chain_services) (reject : chain_fallback) :=
  native_with_fallback ptr (method_entry ptr syms) imports reject.
Definition open_chain_with depth fails ptr syms imports reject :=
  mixed (method_select (Aux:=list nat) (route_at depth))
    (frame_participant (extended_api (Aux:=list nat) nested_api) (nested_bodies depth fails))
    (native_chain_with ptr syms imports reject).

Definition native_chain ptr syms imports := native_chain_with ptr syms imports chain_default.
Definition open_chain depth fails ptr syms imports :=
  open_chain_with depth fails ptr syms imports chain_default.

Section Relay.
  Context {B : Type}.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable imports : chain_services.
  Variable reject : chain_fallback.
  Local Notation p := (open_chain_with depth fails ptr syms imports reject).
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation native := (native_chain_with ptr syms imports reject).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state ((unit * list nat) * state) nat)}.
  Variable δ : gname.
  Variable log : list nat.
  Local Notation w := (tt,log).
  Local Notation entry := (stack_call p δ).
  Local Notation token := (machine_token (W:=(unit*list nat)*state) (Id:=nat) δ).
  Variable active : state -> B -> Prop.
  Variable ready : iProp Σ.
  Variable post : B -> api_result nat nat -> (unit * list nat) * state -> iProp Σ.

  Definition passes f xs :=
    ∀ σ saved, active σ saved ->
    token ((w,σ),None) -∗ ready -∗
    run entry (f,xs) (frame_reply δ (post saved)).

  Hypothesis relay : ∀ x, passes x [] -> passes 10 [x].
  Hypothesis leaf : passes (next_method fails 0).1 [(next_method fails 0).2].

  Lemma chain_thunk i : i ≤ depth -> passes (thunk_id i) [].
  Proof.
    induction i as [|i IH]; intros Hle.
    - intros σ slots Hstack. iIntros "Ht Hr".
      iApply (wp_forward_thunk choose api bodies native δ (thunk_id 0)
        (next_method fails 0).1 (next_method fails 0).2 (Thunk 0)
        (thunk_code_id depth 0) (w,σ) _ (route_thunk depth 0 Hle) eq_refl with "Ht").
      iIntros "Ht". by iApply (leaf _ _ Hstack with "Ht Hr").
    - intros σ slots Hstack. iIntros "Ht Hr".
      iApply (wp_forward_thunk choose api bodies native δ (thunk_id (S i)) 10 (thunk_id i)
        (Thunk (S i)) (thunk_code_id depth (S i)) (w,σ) _
        (route_thunk depth (S i) Hle) eq_refl with "Ht").
      iIntros "Ht".
      by iApply (relay _ (IH ltac:(lia)) _ _ Hstack with "Ht Hr").
  Qed.

  Theorem through_chain : passes 13 [10;thunk_id depth].
  Proof.
    intros σ slots Hstack. iIntros "Ht Hr".
    iApply (wp_forward_caller choose api bodies native δ 13 10 (thunk_id depth) Outer 14
      (w,σ) _ eq_refl eq_refl with "Ht").
    iIntros "Ht".
    by iApply (relay _ (chain_thunk _ (Nat.le_refl depth)) _ _ Hstack with "Ht Hr").
  Qed.
End Relay.
