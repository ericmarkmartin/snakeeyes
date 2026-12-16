From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup Interop.
From SnakeEyes.Iris Require Import Contract Interop ItemCalls Effects Loan FilteredLookup.
From SnakeEyes.Palladium Require Import PublicBinding FrameProjection DescriptorContract
  HookStackGraph HookStackModel HookStackProgram HookStackLookup.

(* A client can choose the service or the user-defined dynamic
   wrapper. Both provide the same operation using any implementation
   of the call convention. No stack or native state is exposed. *)
Section Client.
  Context {Σ : gFunctors}.
  Variable accept : bool.
  Variable runtime : hook_state -> option nat -> iProp Σ.
  Variable hold : nat -> iProp Σ.
  Variable entry : binding Σ (nat * list nat) (api_result nat nat).
  Local Notation m := (hooked_semantics accept).
  Local Notation linked := (call_spec m runtime hold entry).
  Local Notation state fn := (registered_state runtime hold fn).

  Definition hook_query fn :=
    item_call_spec (state fn) hold hold hold (public_lookup accept) (registered_pair fn entry).

  Lemma hook_query_from_calls fn :
    (fn = 3 ∨ fn = 22) ->
    linked -∗ hook_query fn.
  Proof.
    intros Hfn. apply (pair_service m runtime hold fn entry (public_lookup accept)).
    intros x n w r t. destruct Hfn as [-> | ->]; [apply service_lookup|apply variable_lookup].
  Qed.

  Lemma hook_query_attributes fn unicode :
    hook_query fn -∗
    strong_get_spec (hooked_model accept (hooked_calls accept)) Attribute
      (state fn) unicode (pair_loan hold hold) hold (registered_pair fn entry).
  Proof.
    iIntros "#H !>" (x n w _) "[Hx Hn] Hw".
    iApply (run_effect_wand with "(H Hx Hn Hw)").
    iIntros (out after _) "(Hx & Hn & Ho)". by iFrame.
  Qed.
End Client.

Section Binding.
  Context {Σ : gFunctors} {V Frame Native : Type}.
  Variable accept : bool.
  Variable view : V -> hook_state.
  Variable valid : V -> Prop.
  Variable runtime : V -> option nat -> iProp Σ.
  Variable hold : nat -> iProp Σ.
  Variable actual : call_semantics V nat nat Frame Native.
  Variable entry : binding Σ (nat * list nat) (api_result nat nat).

  Theorem projected_query fn :
    (fn = 3 ∨ fn = 22) ->
    projects_calls view valid (hooked_calls accept) (call actual) ->
    call_spec actual runtime hold entry -∗
    hook_query accept (public_state view valid runtime) hold entry fn.
  Proof.
    intros Hfn Hproject. iIntros "H".
    iApply (hook_query_from_calls _ _ _ _ _ Hfn).
    by iApply (project_call_spec _ _ _ _ _ _ _ Hproject with "H").
  Qed.
End Binding.
